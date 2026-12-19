import CriticalSets.Prescribed

/-! Theorem 1.2 in the paper's own terms. The edge threshold is the least
cardinality of an edge subset whose deletion lowers the chromatic number.
The final statement uses only Mathlib vocabulary. -/
namespace CriticalSets.Regular
open SimpleGraph
open scoped Classical

theorem theorem_1_2 (k : ℕ) (hk : 4 ≤ k) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    (∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {s : ℕ}, 0 < s →
      G.chromaticNumber = ↑k →
      (∀ v : V, (G.induce {x | x ≠ v}).chromaticNumber = ↑(k-1 : ℕ)) →
      IsLeast {t : ℕ | ∃ F : Finset (Sym2 V), (↑F : Set _) ⊆ G.edgeSet ∧
        F.card = t ∧ (G.deleteEdges ↑F).chromaticNumber < ↑k} s →
      (k-1)*s ≤ G.minDegree ∧
      a * ((s:ℝ)^(((k:ℝ)-2)/((k:ℝ)-3)) +
        G.minDegree * (if k = 4 then Real.log (2*s) else 1)) ≤ Fintype.card V) ∧
    (∀ s D n : ℕ, 0 < s → 0 < D → 0 < n →
      A * s ≤ D →
      A * ((s:ℝ)^(((k:ℝ)-2)/((k:ℝ)-3)) + D * (if k = 4 then Real.log (2*s) else 1)) ≤ n →
      Even (n*D) →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
        G.IsRegularOfDegree D ∧ G.CliqueFree 3 ∧ G.chromaticNumber = ↑k ∧
        (∀ v : V, (G.induce {x | x ≠ v}).chromaticNumber = ↑(k-1 : ℕ)) ∧
        IsLeast {t : ℕ | ∃ F : Finset (Sym2 V), (↑F : Set _) ⊆ G.edgeSet ∧
          F.card = t ∧ (G.deleteEdges ↑F).chromaticNumber < ↑k} s) := by
  obtain ⟨a,ha,hl⟩ := necessary k hk
  obtain ⟨A,hA,hu⟩ := sufficient k hk
  have eq : (↑(k-1 : ℕ) : ℕ∞) + 1 = ↑k := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  refine ⟨a,A,ha,hA,?_,?_⟩
  · intro V _ _ G _ s hs hc hv ht
    refine hl G hs ⟨hc.trans eq.symm,hv,?_⟩
    intro F hF hf
    rw [eq]
    refine le_antisymm ((chromaticNumber_mono G (deleteEdges_le _)).trans hc.le) ?_
    exact le_of_not_gt fun h => hf.not_ge (ht.2 (show F.card ∈ _ from ⟨F,hF,rfl,h⟩))
  intro s D n hs hd hn he ho hp
  obtain ⟨V,v,G,hv,hg,hf,⟨hc,hx,hm⟩,F,hF,hcF,hq⟩ := hu s D n hs hd hn he ho hp
  refine ⟨V,v,G,hv,hg,hf,hc.trans eq,hx,⟨F,hF,hcF,?_⟩,?_⟩
  · exact lt_of_le_of_lt hq.chromaticNumber_le (ENat.natCast_lt_natCast.mpr (by omega))
  rintro t ⟨E,hE,rfl,hlt⟩
  exact le_of_not_gt fun h => hlt.ne ((hm E hE h).trans eq)

end CriticalSets.Regular
