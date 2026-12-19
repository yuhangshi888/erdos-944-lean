import CriticalSets.RegularExact
/-! Sufficient input data for exact resistance after excising the marked edges.
Only the s untouched members of a group are used. -/
namespace CriticalSets.Regular
open SimpleGraph
open scoped Classical

def Forces {V K : Type} (G : SimpleGraph V) (q s : ℕ) (m : K → (Fin s ↪ V)) : Prop :=
  ∀ (c : V → Fin q) (t : K → Fin s), ∃ i y, (∀ j, m i j ≠ y) ∧
    G.Adj (m i (t i)) y ∧ c (m i (t i)) = c y

theorem resistance {V K : Type} {G : SimpleGraph V} {q s : ℕ} {m : K → (Fin s ↪ V)}
    (h : Forces G q s m) (F : Finset (Sym2 V)) (hf : F.card < s) :
    ¬(G.deleteEdges ↑F).Colorable q := by
  rintro ⟨c⟩
  have hrep (i : K) : ∃ t, ∀ y, (∀ j, m i j ≠ y) → s(m i t, y) ∉ F := by
    by_contra! e
    choose y hy hey using e
    let f : Fin s → F := fun t => ⟨s(m i t,y t),hey t⟩
    have hinj : Function.Injective f := by
      intro l r hh
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hh :
        s(m i l,y l) = s(m i r,y r)) with he|he
      · exact (m i).injective he.1
      · exact (hy r l he.1).elim
    have hl := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin,Fintype.card_coe] at hl
    omega
  choose t ht using hrep
  obtain ⟨i,y,hy,he,hc⟩ := h c t
  exact c.valid (deleteEdges_adj.mpr ⟨he,ht i y hy⟩) hc

variable {I K : Type} {X Y J : I → Type} {q s D H : ℕ}
    [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] [∀ i, Fintype (J i)] [Nonempty (Space X Y)]

/-- Completion theorem for an arbitrary number of blocks. The input graph is
the adjusted, uncompleted one, with the two half-degree requirements and
the forcing and palette properties stated separately. -/
theorem complete_certificate {G : SimpleGraph (Space X Y)} {p : ∀ i, X i → J i}
    (h : Ready G p D H) (ht : G.CliqueFree 3) (ha : Apart G)
    (hs : 0 < s) {m : K → (Fin s ↪ Space X Y)} (force : Forces G q s m)
    (holes : ∀ v, Palette G p q (fun x y => x ≠ v ∧ y ≠ v))
    (F : Finset (Sym2 (Space X Y))) (hF : (↑F : Set _) ⊆ G.edgeSet) (hsize : F.card = s)
    (mark : Palette G p q (fun x y => s(x,y) ∉ F)) :
    ∃ T : SimpleGraph (Space X Y), G ≤ T ∧ T.IsRegularOfDegree D ∧ T.CliqueFree 3 ∧
      Exact T q s :=
  finish h ht ha hs (resistance force) holes F hF hsize mark

end CriticalSets.Regular
