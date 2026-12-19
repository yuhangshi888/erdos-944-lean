import CriticalSets.Parameters

/-! Families of punctured three-colourings. Pruning a hole with at most
one remaining colour erases at least s vertex-colour incidences. -/

noncomputable section
namespace CriticalSets.Rows
open Finset SimpleGraph
open scoped Classical

variable {X : Type*} [Fintype X] {G : SimpleGraph X} {s : ℕ}
abbrev Color := Fin 3
abbrev Family (X : Type*) := X → X → Color

structure Sound (G : SimpleGraph X) (s : ℕ) (c : Family X) : Prop where
  ok : ∀ v x y, x ≠ v → y ≠ v → G.Adj x y → c v x ≠ c v y
  many : ∀ x a, s ≤ (univ.filter (fun y => G.Adj x y ∧ c x y = a)).card

variable (c : Family X) (Y : Finset X)

def palette (x : X) := (Y.erase x).image (fun v => c v x)
def uses := univ.filter (fun p : X × Color => p.2 ∈ palette c Y p.1)
def pruned := ∀ x ∈ Y, 2 ≤ (palette c Y x).card
def block (x : X) (a : Color) := Y.filter (fun v => v ≠ x ∧ c v x = a)

omit [Fintype X] in
lemma mem_palette (x : X) (a : Color) :
    a ∈ palette c Y x ↔ ∃ v ∈ Y, v ≠ x ∧ c v x = a := by
  simp [palette,and_assoc,and_left_comm]

omit [Fintype X] in
lemma row {x v : X} (hv : v ∈ Y) (he : x ≠ v) :
    c v x ∈ palette c Y x :=
  (mem_palette c Y _ _).mpr ⟨v,hv,he.symm,rfl⟩

omit [Fintype X] in
lemma nonempty (hy : 2 ≤ Y.card) (x : X) : (palette c Y x).Nonempty := by
  by_contra hn
  have h : Y.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    have hh : ∀ u ∈ Y, x = u := fun u hu => by
      by_contra ne; exact hn ⟨_,row c Y hu ne⟩
    exact (hh _ hv).symm.trans (hh _ hw)
  omega

lemma use (x : X) (a : Color) :
    (x,a) ∈ uses c Y ↔ a ∈ palette c Y x := by simp [uses]

lemma weight : (uses c Y).card ≤ 3 * Fintype.card X := by
  simpa [Color,Fintype.card_prod,mul_comm] using card_le_univ (uses c Y)

omit [Fintype X] in
lemma smaller {Z : Finset X} (h : Z ⊆ Y) (x : X) : palette c Z x ⊆ palette c Y x :=
  image_mono _ (erase_subset_erase _ h)

lemma fewer {Z : Finset X} (h : Z ⊆ Y) : uses c Z ⊆ uses c Y := by
  rintro ⟨x,a⟩ he
  exact (use c Y _ _).mpr (smaller c Y h x ((use c Z _ _).mp he))

omit [Fintype X] in
lemma block_sub (x : X) (a : Color) : block c Y x a ⊆ Y := filter_subset _ _

omit [Fintype X] in
lemma fixed_block (x : X) (a : Color) :
    ∀ v ∈ block c Y x a, c v x = a := fun _ hv => (mem_filter.mp hv).2.2

/-- All incidences (y,a) on a neighbour y are lost whenever the row
family is restricted to rows assigning a to x. -/
lemma gone (H : Sound G s c) {Z : Finset X} {x : X} {a : Color}
    (hx : x ∉ Z) (h : ∀ v ∈ Z, c v x = a) {y : X} (hy : G.Adj x y) :
    a ∉ palette c Z y := by
  intro he
  obtain ⟨v,hv,hn,hv'⟩ := (mem_palette _ _ _ _).mp he
  exact H.ok v x y (by rintro rfl; contradiction) hn.symm hy ((h v hv).trans hv'.symm)

lemma erase_drop (H : Sound G s c) (x : X) (hx : x ∈ Y)
    (hl : (palette c Y x).card ≤ 1) :
    (uses c (Y.erase x)).card + s ≤ (uses c Y).card := by
  have hh : ∃ a, ∀ v ∈ Y.erase x, c v x = a := by
    by_cases he : (Y.erase x).Nonempty
    · obtain ⟨v,hv⟩ := he
      exact ⟨c v x,fun w hw => card_le_one.mp hl _ (mem_image_of_mem _ hw) _
        (mem_image_of_mem _ hv)⟩
    · exact ⟨0,fun v hv => (he ⟨v,hv⟩).elim⟩
  obtain ⟨a,ha⟩ := hh
  have hp : s ≤ ((uses c Y) \ (uses c (Y.erase x))).card := by
    refine (H.many x a).trans (card_le_card_of_injOn (fun y => (y,a)) ?_ ?_)
    · intro y hy
      obtain ⟨he,hc⟩ := (mem_filter.mp hy).2
      refine mem_sdiff.mpr ⟨(use c Y y a).mpr ?_,fun h =>
        gone c H (notMem_erase x Y) ha he ((use c _ _ _).mp h)⟩
      exact (mem_palette _ _ _ _).mpr ⟨x,hx,he.ne,hc⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).1
  have := card_sdiff_add_card_eq_card (fewer c Y (erase_subset x Y))
  omega

lemma prune_cost (H : Sound G s c) :
    ∃ Z ⊆ Y, pruned c Z ∧ (Y.card - Z.card) * s + (uses c Z).card ≤ (uses c Y).card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hy : pruned c Y
    · exact ⟨Y,Subset.rfl,hy,by simp⟩
    unfold pruned at hy
    push Not at hy
    obtain ⟨x,hx,h⟩ := hy
    have hd := erase_drop c Y H x hx (by omega)
    obtain ⟨Z,hz,h₁,h₂⟩ := ih (Y.erase x) (erase_ssubset hx)
    refine ⟨Z,hz.trans (erase_subset _ _),h₁,?_⟩
    have he : Y.card - Z.card = ((Y.erase x).card - Z.card)+1 := by
      have := card_le_card hz
      have := card_erase_add_one hx
      omega
    rw [he,add_mul,one_mul]
    omega

def budget (X : Type*) [Fintype X] (s : ℕ) := 3 * Fintype.card X / s

lemma prune (H : Sound G s c) (hs : 0 < s) :
    ∃ Z ⊆ Y, pruned c Z ∧ Y.card ≤ Z.card + budget X s := by
  obtain ⟨Z,hz,hp,h⟩ := prune_cost c Y H
  refine ⟨Z,hz,hp,?_⟩
  have hl : Y.card - Z.card ≤ budget X s :=
    (Nat.le_div_iff_mul_le hs).mpr (le_trans (Nat.le_add_right _ _) (h.trans (weight c Y)))
  omega

lemma safe (H : Sound G s c) (hp : pruned c Y) {x : X} {a : Color}
    (he : palette c Y x = {a}) {y : X} (h : G.Adj x y) :
    a ∉ palette c Y y := by
  apply gone c H _ _ h
  · intro hx
    simpa [he] using hp x hx
  · intro v hv
    have hne : x ≠ v := by intro eq; subst v; simpa [he] using hp _ hv
    simpa [he] using row c Y hv hne

end CriticalSets.Rows
