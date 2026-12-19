import CriticalSets.Dominant

/-! A second upper bound for four colours.  The branching step uses
the loss of available colours at neighbours, as in E. Yang's sparse
certificate argument for edge-critical graphs. Here the family
of punctured colourings is pruned instead of extracting a certificate. -/

noncomputable section
namespace CriticalSets
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {s D : ℕ}

namespace Rows
variable {c : Family X}

def valency (G : SimpleGraph X) (x : X) :=
  (univ.filter (fun y => G.Adj x y)).card

lemma step (H : Sound G s c) (hs : 0 < s) (hn : ¬G.Colorable 3)
    (hb : 1 ≤ budget X s) (hd : ∀ x, D ≤ Rows.valency G x)
    (Y : Finset X) (hy : 24 * budget X s < Y.card) :
    ∃ Z, Y.card ≤ 8*Z.card ∧ 2*(uses c Z).card + D ≤ 2*(uses c Y).card := by
  obtain ⟨W,hw,hp,hl⟩ := prune c Y H hs
  obtain ⟨x,a,b,hx,he,ha,hb'⟩ := two c W H hs hn hb (by omega)
  have hg := (hd x).trans (two_lost c W H hp (by omega) x hx a b he)
  have hcolor : ∃ d, W.card ≤ 7*(block c W x d).card ∧ D ≤ 2*lost c W x d := by
    by_cases h : D ≤ 2*lost c W x a
    · exact ⟨a,ha,h⟩
    · exact ⟨b,hb',by omega⟩
  obtain ⟨d,hf,ht⟩ := hcolor
  have h₁ := card_le_card (fewer c Y hw)
  have h₂ := card_sdiff_add_card_eq_card (fewer c W (block_sub c W x d))
  unfold lost at ht
  exact ⟨block c W x d,by omega,by omega⟩

lemma shrink (H : Sound G s c) (hs : 0 < s) (hn : ¬G.Colorable 3)
    (hb : 1 ≤ budget X s) (hd : ∀ x, D ≤ Rows.valency G x)
    (t : ℕ) (Y : Finset X) (ht : 2*(uses c Y).card < (t+1)*D) :
    Y.card ≤ 24*budget X s*8^t := by
  induction t generalizing Y with
  | zero =>
    rw [pow_zero,mul_one]
    by_contra! h
    obtain ⟨_,_,h'⟩ := step H hs hn hb hd Y h
    rw [zero_add,one_mul] at ht
    omega
  | succ t ih =>
    by_cases h : Y.card ≤ 24*budget X s
    · exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
    obtain ⟨Z,hz,h'⟩ := step H hs hn hb hd Y (by omega)
    rw [Nat.add_mul _ 1 D,one_mul] at ht
    rw [pow_succ,←mul_assoc,mul_comm _ 8]
    exact hz.trans (Nat.mul_le_mul_left _ (ih Z (by omega)))

end Rows

/-- A quantitative trade-off. A vertex-critical four-chromatic graph
of minimum degree at least D has tolerance s-1 only if
s ≤ 72 · 8^⌊6n/D⌋. -/
theorem degree_bound [Nonempty X] [DecidableRel G.Adj] (hg : Qualifies G 3 s)
    (hD : 0 < D) (hδ : D ≤ G.minDegree) :
    s ≤ 72 * 8^(6*Fintype.card X/D) := by
  by_cases he : s = 0
  · rw [he]; exact Nat.zero_le _
  have hs : 0 < s := by omega
  choose c hc using hg.punctures (by decide)
  have H : Rows.Sound G s c := ⟨hc,fun x a => many_neighbors hg x (c x) (hc x) a⟩
  have hn : ¬G.Colorable 3 :=
    (chromaticNumber_eq_iff_colorable_not_colorable.mp hg.1).2
  have hd : ∀ x, D ≤ Rows.valency G x := by
    intro x
    apply (hδ.trans (G.minDegree_le_degree x)).trans
    rw [←card_neighborFinset_eq_degree]
    apply card_le_card
    intro v hv
    simpa only [Rows.valency,mem_filter,mem_univ,true_and] using (G.mem_neighborFinset x _).mp hv
  let n := Fintype.card X
  have hb : 1 ≤ Rows.budget X s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    obtain ⟨x⟩ := ‹Nonempty X›
    have hle := (H.many x 0).trans (card_le_univ _)
    omega
  let t := 6*n/D
  have ht : 2*(Rows.uses c univ).card < (t+1)*D := by
    have hw := Rows.weight c univ
    have hl : 6*n < (t+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (by omega)
    unfold n at hl; omega
  have h := Rows.shrink H hs hn hb hd t univ ht
  rw [card_univ] at h
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=X))
  have hq : Rows.budget X s * s ≤ 3*Fintype.card X := Nat.div_mul_le_self _ _
  change s * Fintype.card X ≤ 72 * 8 ^ t * Fintype.card X
  nlinarith only [Nat.mul_le_mul_right s h,Nat.mul_le_mul_right (24*8^t) hq]

end CriticalSets
