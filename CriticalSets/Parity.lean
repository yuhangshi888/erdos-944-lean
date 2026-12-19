import CriticalSets.Totals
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
lemma even_pay {V : Type} [Fintype V] {t : ℕ} (p q : V → Prop)
    (hd : ∀ v, p v → q v → False) (hq : Even (∑ v, if q v then 1 else (0:ℕ)))
    (f : Fin (2*t) → V → ℕ)
    (hf : ∀ a v, f a v = if p v ∨ a.val < t ∧ q v then 1 else 0) :
    Even (∑ a, ∑ v, f a v) := by
  have he (a v) : f a v = (if p v then 1 else 0) +
      (if a.val < t then if q v then 1 else 0 else 0) := by
    rw [hf]; split_ifs <;> first | rfl | grind
  simp_rw [he,Finset.sum_add_distrib]
  apply Even.add
  · rw [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (even_two.mul_right _).mul_right _
  apply Finset.even_sum
  intro a _
  by_cases ha : a.val < t
  · simp_rw [ite_eq_left ha]; exact hq
  simp [ha]

namespace MapTo
variable (Q : MapTo M H s)
  (P : CriticalSets.Palette C J) (D : Plan C B) (hH : H.Sound D.toChart P)
  [Fintype B] [Fintype G] [∀ i, Fintype (A i)]

omit [Fintype C] [Fintype B] [Fintype G] in
lemma grid_size (i : I C B n) (hi : i.2.2.2 = some false)
    (k : Cell r) (j : J) (x : Word h) :
    (∑ y : A i, if M.layer (core i y) = k ∧ M.hit (core i y) j x then (1:ℕ) else 0) =
      (2^h)^(card J-1) := by
  rcases i with ⟨c,a,t,l⟩
  change l = _ at hi
  subst l
  let i := homeG c a t
  let e := M.grid c a t
  have he (p) : M.layer (core i (e p)) = k ∧ M.hit (core i (e p)) j x ↔
      p.1 = k ∧ p.2 j = x := by
    have hh := M.gpos c a t p
    change (M.tiles i).layer (e p) = k ∧ (M.tiles i).hit (e p) j x ↔ _
    have ht : (M.tiles i).hit (e p) j x ↔ (M.tiles i).home (e p) j = x :=
      ⟨(M.tiles i).single (.inr rfl) _ _ _,fun h => h ▸ (M.tiles i).inside _ _⟩
    rw [ht,show (M.tiles i).layer (e p) = p.1 from hh.1,
      show (M.tiles i).home (e p) = p.2 from hh.2]
  have eq := Fintype.sum_equiv e (fun p => if p.1 = k ∧ p.2 j = x then 1 else (0:ℕ))
    (fun y => if M.layer (core i y) = k ∧ M.hit (core i y) j x then 1 else 0)
    (fun p => by simp only [he])
  refine eq.symm.trans ?_
  rw [sum_prod_type,Fintype.sum_eq_single k]
  · simpa only [true_and] using slice_card j x
  intro z hz; simp [hz]

include hH
omit [Fintype B] [Fintype G] in
lemma light_core (hh : 0 < h) (hj : 2 ≤ card J) (g : G) (i : I C B n) :
    Even (∑ y : A i, if light (M:=M) (H:=H) P D g (core i y) then 1 else (0:ℕ)) := by
  by_cases he : ∃ y : A i, light (M:=M) (H:=H) P D g (core i y)
  swap
  · push Not at he
    simp [he]
  obtain ⟨y,⟨p,rfl,hp⟩,hiy⟩ := he
  have he (v : A i) : light (M:=M) (H:=H) P D (H.emit p) (core i v) ↔
      M.layer (core i v) = p.2.2.2.1 ∧
      M.hit (core i v) (axis P (D.target p.2.2.1) p.2.2.2.2.1) p.2.2.2.2.2 := by
    constructor
    · rintro ⟨⟨q,hq,hv⟩,_⟩
      obtain rfl := hH.eInj hq
      exact hv.2
    exact fun e => ⟨⟨p,rfl,hp.1,e⟩,hiy⟩
  simp_rw [he]
  rw [grid_size i hiy.1]
  exact (even_two.pow_of_ne_zero hh.ne').pow_of_ne_zero (by omega)

omit [Fintype G] in
lemma light_all (hh : 0 < h) (hj : 2 ≤ card J) (g : G) :
    Even (∑ y : Room A J h r, if light (M:=M) (H:=H) P D g y then 1 else (0:ℕ)) := by
  rw [Fintype.sum_sigma]
  apply Finset.even_sum
  intro i _
  rw [sum_sum_type]
  apply Even.add (light_core P D hH hh hj g i)
  have hn (y : Fin 5 × Tank J h r) : ¬light (M:=M) (H:=H) P D g ⟨i,.inr y⟩ :=
    fun e => Option.some_ne_none _ e.2.2
  simp [hn]

lemma even_core (hh : 0 < h) (hj : 2 ≤ card J) (i : I C B n) :
    Even (∑ v : A i, (Q.old P D hH).degree (core i v)) := by
  simp_rw [Q.degree P D hH]
  rw [Finset.sum_comm]
  apply Finset.even_sum
  intro g _
  rw [Finset.sum_comm]
  simp_rw [Q.shares_blocks P D]
  rw [Finset.sum_add_distrib,Finset.sum_ite_irrel,sum_const_zero]
  apply Even.add
  · split
    · exact even_pay (Q.full P D g) _ (fun _ => Q.disjoint P D hH)
        (light_all P D hH hh hj g) (Q.pay P D g) (fun _ _ => by unfold pay fire; split_ifs <;> rfl)
    exact Even.zero
  exact even_pay (fun x => Q.full P D g (core i x)) _
    (fun _ => Q.disjoint P D hH) (light_core P D hH hh hj g i)
    (fun a x => Q.pay P D g a (core i x)) (fun _ _ => by unfold pay fire; split_ifs <;> rfl)

end MapTo
end CriticalSets.Rail
