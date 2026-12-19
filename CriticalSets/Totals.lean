import CriticalSets.Direct
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}
open Regular
variable {A : I C B n → Type} {S G E F : Type} [Fintype J] [Fintype C]
  {P : CriticalSets.Palette C J} {D : Plan C B}
  {M : Floor A J h r}
  {H : Circuit C (Label C B) B J S G E F n h R r}

open Finset
def tailJ (j : J) := {k : J // k ≠ j}
lemma slice_card (j : J) (x : Word h) :
    (∑ l : Address J h, if l j = x then 1 else 0) = (2^h)^(card J - 1) := by
  let e := Equiv.piSplitAt j (fun _ => Word h)
  have he : card {k : J // k ≠ j} = card J - 1 := by
    rw [card_subtype_compl (fun k => k = j),card_subtype_eq]
  rw [Fintype.sum_equiv e (fun l => if l j = x then 1 else 0) (fun p => if p.1 = x then 1 else (0:ℕ)) (fun _ => rfl),
    sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,card_fun,card_bool,Fintype.card_fin,he]

namespace MapTo
variable (Q : MapTo M H s)
  (P : CriticalSets.Palette C J) (D : Plan C B) (hH : H.Sound D.toChart P)
  [Fintype B] [Fintype G] [∀ i, Fintype (A i)]

def pay (g : G) (a : Fin (2*s)) (y : Room A J h r) : ℕ :=
  if Q.fire P D g a y then 1 else 0
def owes (x y : Room A J h r) (t : G × Fin (2*s)) :=
  if Q.many t.1 t.2 = x then Q.pay P D t.1 t.2 y else 0

omit [Fintype B] [∀ i, Fintype (A i)] in
lemma owe (x y) : (∑ t, Q.owes P D x y t) = if Q.arrow P D x y then 1 else 0 := by
  by_cases h : Q.arrow P D x y
  · obtain ⟨t,he,hf⟩ := h
    rw [ite_eq_left (show Q.arrow P D x y from ⟨t,he,hf⟩),Fintype.sum_eq_single t]
    · simp [owes,pay,he,hf]
    intro z hn
    exact ite_eq_right (fun e => hn (Sum.inr.inj (Q.put.injective (e.trans he.symm))))
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro t _
  unfold owes pay
  split_ifs <;> first | rfl | exact (h ⟨t,by assumption,by assumption⟩).elim

def shares (g : G) (a : Fin (2*s)) (x : Room A J h r) :=
  (if Q.many g a = x then ∑ y, Q.pay P D g a y else 0) + Q.pay P D g a x

include hH
lemma degree (x) : (Q.old P D hH).degree x = ∑ g, ∑ a, Q.shares P D g a x := by
  have eq (y) :
      (if (Q.old P D hH).Adj x y then 1 else 0) =
        ∑ t, (Q.owes P D x y t + Q.owes P D y x t) := by
    rw [sum_add_distrib,Q.owe,Q.owe]
    by_cases he : (Q.old P D hH).Adj x y
    · rw [ite_eq_left he]
      rcases he.elim (Q.ex_go P D) (fun e => (Q.ex_go P D e).symm) with h|h
      · rw [ite_eq_left h,ite_eq_right (Q.arrow_asymm P D hH h),add_zero]
      rw [ite_eq_left h,ite_eq_right (Q.arrow_asymm P D hH h),zero_add]
    have hx : ¬Q.arrow P D x y := fun h => he (Or.inl (Q.toGo P D h))
    have hy : ¬Q.arrow P D y x := fun h => he (Or.inr (Q.toGo P D h))
    rw [ite_eq_right he,ite_eq_right hx,ite_eq_right hy,add_zero]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,card_filter]
  simp_rw [eq]
  rw [Finset.sum_comm,sum_prod_type]
  refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_
  rw [sum_add_distrib]
  simp only [owes,shares,Finset.sum_ite_irrel,sum_const_zero,Fintype.sum_ite_eq]

def inside (i : I C B n) (v : Room A J h r) : Prop := v.1 = i ∧ (loc v).2.2.2 = none
omit hH in
lemma coreSum (i : I C B n) (f : Room A J h r → ℕ) :
    (∑ v, if inside i v then f v else 0) = ∑ x : A i, f (core i x) := by
  rw [Fintype.sum_sigma]
  simp only [sum_sum_type,inside,loc,Sum.elim_inl,Sum.elim_inr,Option.some_ne_none,
    and_false,and_true,ite_false,sum_const_zero,add_zero]
  simp_rw [Finset.sum_ite_irrel,sum_const_zero]
  exact Fintype.sum_ite_eq' i (fun j => ∑ x : A j, f (core j x))

omit hH in
lemma shares_blocks (g : G) (a : Fin (2*s)) (i : I C B n) :
    (∑ x : A i, Q.shares P D g a (core i x)) =
      (if homeG (H.gc g) (H.gi g) (H.gt g) = i then ∑ v, Q.pay P D g a v else 0)
      + ∑ x : A i, Q.pay P D g a (core i x) := by
  simp only [shares,sum_add_distrib]
  congr 1
  rw [← coreSum i (fun v => if Q.many g a = v then ∑ y, Q.pay P D g a y else 0)]
  rw [Fintype.sum_eq_single (Q.many g a)]
  · simp only [ite_true,inside,show (Q.many g a).1 = homeG (H.gc g) (H.gi g) (H.gt g)
      from Q.place _,show (loc (Q.many g a)).2.2.2 = none from Q.isCore _,and_true]
  intro v hv
  simp [Ne.symm hv]

end MapTo
end CriticalSets.Rail
