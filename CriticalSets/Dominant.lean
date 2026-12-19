import CriticalSets.Binary

/-! Frequent values in ternary lists can be fixed simultaneously.
A failure of completion then supplies two frequent values at one
vertex. -/

noncomputable section
namespace CriticalSets.Rows
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {s : ℕ}
variable (c : Family X) (Y : Finset X)

lemma dominant (H : Sound G s c) (hs : 0 < s)
    (hb : 1 ≤ budget X s) (hy : 23 * budget X s ≤ Y.card)
    (large : ∀ x, 3 ≤ (palette c Y x).card →
      ∃ a, 2 * Y.card < 3 * (block c Y x a).card) :
    G.Colorable 3 := by
  let Q := fun Z => Z ⊆ Y ∧ pruned c Z ∧ Y.card < 2*Z.card
  have hp : ∀ Z, Q Z → Z ⊆ Y ∧ pruned c Z ∧ 2 ≤ Z.card := by
    rintro Z ⟨h₁,h₂,h₃⟩; exact ⟨h₁,h₂,by omega⟩
  have hi : ∀ Z W, Q Z → Q W → (Z ∩ W).Nonempty := by
    rintro Z W ⟨hz,_,h₁⟩ ⟨hw,_,h₂⟩
    exact inter_nonempty_of_card_lt_card_add_card hz hw (by omega)
  have hbin : ∀ x ∈ rest c Q univ, (palette c Y x).card ≤ 2 := by
    intro x hx
    by_contra! h
    obtain ⟨a,ha⟩ := large x h
    obtain ⟨Z,hz,pr,_,he,hl⟩ := locked c Y H hs x a (by omega)
    exact (mem_filter.mp hx).2 ⟨Z,a,⟨hz,pr,by omega⟩,he⟩
  obtain ⟨f,_,hf⟩ := extend c Y Q H hp hi univ hbin (binary c Y H hs (by omega) _ hbin)
  exact ⟨Coloring.mk f (fun {x y} h => hf x (mem_univ _) y (mem_univ _) h)⟩

lemma two (H : Sound G s c) (hs : 0 < s) (hn : ¬G.Colorable 3)
    (hb : 1 ≤ budget X s) (hy : 23 * budget X s ≤ Y.card) :
    ∃ x a b, 3 ≤ (palette c Y x).card ∧ a ≠ b ∧
      Y.card ≤ 7*(block c Y x a).card ∧ Y.card ≤ 7*(block c Y x b).card := by
  have bad := mt (dominant c Y H hs hb hy) hn
  push Not at bad
  obtain ⟨x,hx,hsmall⟩ := bad
  have ht := count c Y x
  have := hsmall 0
  have := hsmall 1
  have := hsmall 2
  by_cases h₀ : Y.card ≤ 7*(block c Y x 0).card
  · by_cases h₁ : Y.card ≤ 7*(block c Y x 1).card
    · exact ⟨x,0,1,hx,by decide,h₀,h₁⟩
    · exact ⟨x,0,2,hx,by decide,h₀,by omega⟩
  · exact ⟨x,1,2,hx,by decide,by omega,by omega⟩

def lost (x : X) (a : Color) :=
  (uses c Y \ uses c (block c Y x a)).card

lemma drop_value (H : Sound G s c)
    (x : X) (a : Color) :
    (univ.filter (fun y => G.Adj x y ∧ a ∈ palette c Y y)).card ≤ lost c Y x a := by
  refine card_le_card_of_injOn (fun y => (y,a)) ?_ ?_
  · intro y hy
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hy).2
    have hne : x ∉ block c Y x a := by simp [block]
    exact mem_sdiff.mpr ⟨(use c Y _ _).mpr h₂,fun he =>
      gone c H hne (fixed_block c Y x a) h₁ ((use c _ _ _).mp he)⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1

lemma hit {a b : Color} (hne : a ≠ b) {S : Finset Color} (h : 2 ≤ S.card) :
    a ∈ S ∨ b ∈ S := by
  by_contra! hn
  have ht : S ⊆ univ \ ({a,b} : Finset Color) := by
    intro x hx
    simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
    rintro (rfl | rfl)
    · exact hn.1 hx
    · exact hn.2 hx
  have hh := card_le_card ht
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_pair hne] at hh
  omega

lemma two_lost (H : Sound G s c) (hp : pruned c Y) (hy : 2 ≤ Y.card)
    (x : X) (hx : 3 ≤ (palette c Y x).card) (a b : Color) (he : a ≠ b) :
    (univ.filter (fun y => G.Adj x y)).card ≤ lost c Y x a + lost c Y x b := by
  let N := fun d => univ.filter (fun y => G.Adj x y ∧ d ∈ palette c Y y)
  have hm : palette c Y x = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simpa only [card_univ,Fintype.card_fin] using hx)
  have hsub : (univ.filter fun y => G.Adj x y) ⊆ N a ∪ N b := by
    intro y hy'
    have hg := (mem_filter.mp hy').2
    have h₂ : 2 ≤ (palette c Y y).card := by
      by_contra! h
      have := (nonempty c Y hy y).card_pos
      obtain ⟨d,hd⟩ := card_eq_one.mp (show (palette c Y y).card = 1 by omega)
      exact safe c Y H hp hd hg.symm (by rw [hm]; exact mem_univ _)
    rcases hit he h₂ with ha|hb
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hg,ha⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hg,hb⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (drop_value c Y H x a) (drop_value c Y H x b)))

end CriticalSets.Rows
