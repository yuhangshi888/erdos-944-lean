import CriticalSets.Threshold

/-! The two directions of Theorem 1.2. No assumption about an initial graph,
a routing scheme or any auxiliary choice is made in the sufficient direction. -/
noncomputable section
namespace CriticalSets.Regular
open SimpleGraph Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

theorem sufficient (k : ℕ) (hk : 4 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ (s D n : ℕ), 0 < s → 0 < D → 0 < n →
      A * s ≤ D → A * ((s:ℝ)^(((k:ℝ)-2)/((k:ℝ)-3)) + D * weight k s) ≤ n →
      Even (n*D) →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ G.IsRegularOfDegree D ∧ G.CliqueFree 3 ∧ Exact G (k-1) s := by
  let d := k-2
  have hd : 2 ≤ d := by unfold d; omega
  have he : k = d+2 := by unfold d; omega
  let C := Fin (d+1)
  let J := Fin d
  have hc : card C = d+1 := card_fin _
  have hj : card J = d := card_fin _
  let P := CriticalSets.Palette.make (C:=C) (J:=J) (by omega) (by omega)
  obtain ⟨z⟩ : Nonempty (Bool ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_bool]; omega)
  let L := Tests.link z (Cube.flexibleMesh (d:=d) (by omega))
  let X := Tests.Extras C
  let B := Tests.Test z × Cube.Point d
  let t : Tag C B := Tag.basic P (fun _ => z false) (z false) (z true)
  obtain ⟨A,hA,ht⟩ := Rail.Scale.thresholds d
    (card (Rail.eType C B J X)) (card (Rail.fType C B J)) (card (Copies C B)) k hd he
  refine ⟨A,hA,?_⟩
  intro s D n hs _ _ hD hn hp
  rw [show k-1 = d+1 by omega]
  exact Rail.realize P L t hd hj hc hs hp (ht s D n hs hD hn)

theorem prescribed_degree (k : ℕ) (hk : 4 ≤ k) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      (∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {s : ℕ}, 0 < s → Exact G (k-1) s →
        (k-1)*s ≤ G.minDegree ∧
        a * ((s:ℝ)^(((k:ℝ)-2)/((k:ℝ)-3)) + G.minDegree * weight k s) ≤ Fintype.card V) ∧
      (∀ (s D n : ℕ), 0 < s → 0 < D → 0 < n →
        A * s ≤ D → A * ((s:ℝ)^(((k:ℝ)-2)/((k:ℝ)-3)) + D * weight k s) ≤ n →
        Even (n*D) →
        ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
          Fintype.card V = n ∧ G.IsRegularOfDegree D ∧ G.CliqueFree 3 ∧ Exact G (k-1) s) := by
  obtain ⟨a,ha,hl⟩ := necessary k hk
  obtain ⟨A,hA,hu⟩ := sufficient k hk
  refine ⟨a,A,ha,hA,?_,hu⟩
  intro V _ _ G _ s hs h
  exact hl G hs h.1

end CriticalSets.Regular
