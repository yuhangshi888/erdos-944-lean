import CriticalSets.RegularPools
import Mathlib.Tactic.FinCases
/-! The actual simple graph of new edges on one core and its five pools. -/
namespace CriticalSets.Regular
open Finset SimpleGraph
open scoped Classical

abbrev Block (X Y : Type*) := X ⊕ (Fin 5 × Y)

variable {X Y I : Type*}

structure Wiring (X Y : Type*) where
  feed : X → Finset Y
  ring : RingEdges Y

namespace Wiring
def arc (W : Wiring X Y) : Block X Y → Block X Y → Prop
  | .inl x, .inr (0,y) => y ∈ W.feed x
  | .inr (0,x), .inr (1,y) => y ∈ W.ring.f01 x
  | .inr (0,x), .inr (4,y) => y ∈ W.ring.f04 x
  | .inr (1,x), .inr (2,y) => y ∈ W.ring.f12 x
  | .inr (4,x), .inr (3,y) => y ∈ W.ring.f43 x
  | .inr (2,x), .inr (3,y) => y ∈ W.ring.f23 x
  | _, _ => False

def graph (W : Wiring X Y) : SimpleGraph (Block X Y) where
  Adj x y := W.arc x y ∨ W.arc y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    rintro (x|⟨i,x⟩)
    · simp [arc]
    · fin_cases i <;> simp [arc]

def Coherent (p : X → I) (W : Wiring X Y) : Prop :=
  ∀ x z y, y ∈ W.feed x → y ∈ W.feed z → p x = p z

variable [Fintype X] [Fintype Y]
noncomputable def goal (r : X → ℕ) (H : ℕ) : Block X Y → ℕ
  | .inl x => r x
  | .inr _ => H

lemma degree_sum (W : Wiring X Y) (x : Block X Y) :
    W.graph.degree x = (∑ u : X, if W.graph.Adj x (.inl u) then 1 else 0) +
      ∑ i : Fin 5, ∑ y : Y, if W.graph.Adj x (.inr (i,y)) then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter,
    Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem degrees (W : Wiring X Y) (r : X → ℕ) (H : ℕ)
    (hr : ∀ x, (W.feed x).card = r x) (hb : ∀ y, load W.feed y ≤ H)
    (hf : W.ring.Fills (fun y => H - load W.feed y) H) :
    ∀ x, W.graph.degree x = goal r H x := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hf
  rintro (x|⟨i,y⟩)
  · rw [degree_sum,Fin.sum_univ_five]
    simp [graph,arc,goal,hr]
  · rw [degree_sum,Fin.sum_univ_five]
    simp [load] at hb h0 h1 h2 h3 h4
    fin_cases i <;> simp [graph,arc,goal]
    · rw [h0,Nat.add_sub_of_le (hb y)]
    · exact h1 y
    · exact h2 y
    · rw [add_comm]; exact h3 y
    · exact h4 y

theorem build [Nonempty Y] [Fintype I]
    (p : X → I) (r : X → ℕ) (D H : ℕ)
    (hD : 0 < D) (hH : D ≤ 2 * H) (hr : ∀ x, r x ≤ D)
    (hn : Fintype.card I * D + 2 * Fintype.card X ≤ Fintype.card Y)
    (hN : H ≤ Fintype.card Y) (he : Even (Fintype.card Y * H))
    (he' : Even (∑ x, r x)) :
    ∃ W : Wiring X Y, W.Coherent p ∧ ∀ x, W.graph.degree x = goal r H x := by
  obtain ⟨A,hA,hB,hC⟩ := reserve p r D H hD hH hr hn
  have hs : (∑ y, load A y) = ∑ x, r x := by rw [load_sum]; simp_rw [hA]
  have hle : (∑ y, load A y) ≤ Fintype.card Y * H := by
    simpa using (sum_le_sum (s := univ) (fun y _ => hB y))
  have hx : Even (∑ y, (H - load A y)) := by
    rw [sum_tsub_distrib _ (fun y _ => hB y),sum_const,card_univ,smul_eq_mul,Nat.even_sub hle,hs]
    exact iff_of_true he he'
  obtain ⟨F,hF⟩ := fill_ring _ H hN (fun y => Nat.sub_le H (load A y)) hx
  exact ⟨⟨A,F⟩,hC,degrees _ r H hA hB hF⟩
end Wiring
end CriticalSets.Regular
