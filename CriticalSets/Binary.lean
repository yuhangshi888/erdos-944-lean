import CriticalSets.Pruning
import Mathlib.Algebra.BigOperators.Fin

/-! A two-list completion argument by taking overlapping subfamilies.
At each induction step the unassigned vertices recover the full
original palette. -/

noncomputable section
namespace CriticalSets.Rows
open SimpleGraph Finset
open scoped Classical

variable {X : Type*} {G : SimpleGraph X} {s : ℕ}
variable (c : Family X) (Y : Finset X) (Q : Finset X → Prop)

def fixed (x : X) := ∃ Z a, Q Z ∧ palette c Z x = {a}
def rest (R : Finset X) := R.filter fun x => ¬fixed c Q x

def feasible (G : SimpleGraph X) (R : Finset X) :=
  ∃ f : X → Color, (∀ x ∈ R, f x ∈ palette c Y x) ∧
    ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → f x ≠ f y

lemma count (x : X) :
    Y.card ≤ (block c Y x 0).card + (block c Y x 1).card +
      (block c Y x 2).card + 1 := by
  have he : ∑ a, (block c Y x a).card = (Y.erase x).card := by
    have h := sum_card_fiberwise_eq_card_filter (Y.erase x) univ (fun v => c v x)
    have eq : ∀ a, block c Y x a = (Y.erase x).filter (fun v => c v x = a) := by
      intro a; ext; simp [block,and_assoc,and_left_comm]
    simpa only [eq,mem_univ,filter_true] using h
  rw [Fin.sum_univ_three] at he
  rw [he]
  by_cases hx : x ∈ Y
  · exact (card_erase_add_one hx).ge
  · rw [erase_eq_of_notMem hx]; omega

lemma binary_left {x : X} (h : ¬fixed c Q x) (hy : (palette c Y x).card ≤ 2)
    {Z : Finset X} (hz : Q Z) (he : Z ⊆ Y) (hl : 2 ≤ Z.card) :
    palette c Z x = palette c Y x := by
  have hn := (nonempty c Z hl x).card_pos
  have hne : (palette c Z x).card ≠ 1 := by
    intro h₁
    obtain ⟨a,ha⟩ := card_eq_one.mp h₁
    exact h ⟨Z,a,hz,ha⟩
  exact eq_of_subset_of_card_le (smaller c Y he _) (by omega)

variable [Fintype X]

lemma extend (H : Sound G s c)
    (pr : ∀ Z, Q Z → Z ⊆ Y ∧ pruned c Z ∧ 2 ≤ Z.card)
    (inter : ∀ Z W, Q Z → Q W → (Z ∩ W).Nonempty)
    (R : Finset X)
    (hbin : ∀ x ∈ rest c Q R, (palette c Y x).card ≤ 2)
    (h : feasible c Y G (rest c Q R)) : feasible c Y G R := by
  obtain ⟨f,hf,he⟩ := h
  have hb : ∀ x : X, ∃ a, (fixed c Q x → ∃ Z, Q Z ∧ palette c Z x = {a}) ∧
      (¬fixed c Q x → a = f x) := by
    intro x
    by_cases hx : fixed c Q x
    · obtain ⟨Z,a,hz,ha⟩ := hx
      exact ⟨a,fun _ => ⟨Z,hz,ha⟩,fun hn => (hn ⟨Z,a,hz,ha⟩).elim⟩
    · exact ⟨f x,fun h => (hx h).elim,fun _ => rfl⟩
  choose g hg using hb
  have hall : ∀ x ∈ R, ∀ Z, Q Z → g x ∈ palette c Z x := by
    intro x hx Z hz
    by_cases hfix : fixed c Q x
    · obtain ⟨W,hw,ha⟩ := (hg x).1 hfix
      obtain ⟨v,hv⟩ := inter Z W hz hw
      obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
      have hne : x ≠ v := by
        intro eq; subst v
        simpa [ha] using (pr W hw).2.1 _ hv₂
      have hh : c v x = g x := by simpa [ha] using row c W hv₂ hne
      rw [←hh]
      exact row c Z hv₁ hne
    · have hm : x ∈ rest c Q R := mem_filter.mpr ⟨hx,hfix⟩
      rw [(hg x).2 hfix,binary_left c Y Q hfix (hbin _ hm) hz (pr Z hz).1 (pr Z hz).2.2]
      exact hf _ hm
  have diff : ∀ x y, fixed c Q x → y ∈ R → G.Adj x y → g x ≠ g y := by
    intro x y hx hy hadj eq
    obtain ⟨Z,hz,ha⟩ := (hg x).1 hx
    exact safe c Z H (pr Z hz).2.1 ha hadj (eq.symm ▸ hall y hy _ hz)
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases hb' : fixed c Q x
    · obtain ⟨Z,hz,_⟩ := (hg x).1 hb'
      exact smaller c Y (pr Z hz).1 _ (hall _ hx _ hz)
    rw [(hg x).2 hb']
    exact hf _ (mem_filter.mpr ⟨hx,hb'⟩)
  · intro x hx y hy hadj
    by_cases fx : fixed c Q x
    · exact diff _ _ fx hy hadj
    by_cases fy : fixed c Q y
    · exact (diff _ _ fy hx hadj.symm).symm
    rw [(hg x).2 fx,(hg y).2 fy]
    exact he _ (mem_filter.mpr ⟨hx,fx⟩) _ (mem_filter.mpr ⟨hy,fy⟩) hadj

lemma locked (H : Sound G s c) (hs : 0 < s) (x : X) (a : Color)
    (ha : budget X s + 2 ≤ (block c Y x a).card) :
    ∃ Z ⊆ Y, pruned c Z ∧ 2 ≤ Z.card ∧ palette c Z x = {a} ∧
      (block c Y x a).card ≤ Z.card + budget X s := by
  obtain ⟨Z,hz,hp,hl⟩ := prune c (block c Y x a) H hs
  refine ⟨Z,hz.trans (block_sub c Y _ _),hp,by omega,?_,hl⟩
  have hne := nonempty c Z (by omega) x
  have sub : palette c Z x ⊆ {a} := by
    intro b hb
    obtain ⟨v,hv,_,he⟩ := (mem_palette c Z x b).mp hb
    exact mem_singleton.mpr (he.symm.trans (fixed_block c Y x a v (hz hv)))
  exact eq_of_subset_of_card_le sub (by rw [card_singleton]; exact hne.card_pos)

lemma binary (H : Sound G s c) (hs : 0 < s)
    (hy : 3 * (budget X s + 2) + 1 ≤ Y.card)
    (R : Finset X) (hb : ∀ x ∈ R, (palette c Y x).card ≤ 2) :
    feasible c Y G R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : R.Nonempty
    · obtain ⟨x,hx⟩ := h
      have ha : ∃ a, budget X s + 2 ≤ (block c Y x a).card := by
        have ht := count c Y x
        by_contra! he
        have := he 0
        have := he 1
        have := he 2
        omega
      obtain ⟨a,ha⟩ := ha
      obtain ⟨Z,hz,hp,hl,he,_⟩ := locked c Y H hs x a ha
      let Q : Finset X → Prop := fun W => W = Z
      have hsub : rest c Q R ⊂ R := by
        refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,?_⟩
        intro hh
        exact (mem_filter.mp hh).2 ⟨Z,a,rfl,he⟩
      have hbb := fun y (h : y ∈ rest c Q R) => hb y ((mem_filter.mp h).1)
      apply extend c Y Q H _ _ _ hbb (ih _ hsub hbb)
      · intro W hW
        change W = Z at hW
        subst W; exact ⟨hz,hp,hl⟩
      · intro W V eW eV
        change W = Z at eW
        change V = Z at eV
        subst W; subst V
        rw [inter_self]; exact card_pos.mp (by omega)
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 0,by simp,by simp⟩

end CriticalSets.Rows
