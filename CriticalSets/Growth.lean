import CriticalSets.Coordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Counting widths.  The sum of the d-th roots of all levels is
bounded geometrically, without a factor proportional to tree height. -/

noncomputable section
namespace CriticalSets
open Fintype
open scoped Classical
set_option synthInstance.maxSize 1024

lemma series (t : ℕ) :
    ∑ i : Fin (t+1), 2^((i:ℕ)+1) ≤ (4:ℕ)*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    rw [pow_succ,pow_succ]
    omega

lemma levels (d t : ℕ) (hd : 0 < d) :
    (∑ i : Fin (d*t+1), 2^(i.val/d+1)) ≤ 4*d*2^t := by
  let f : Fin (d*t+1) → Fin (t+1) × Fin d :=
    fun i => (⟨i.val/d,by
      rw [Nat.div_lt_iff_lt_mul hd,add_mul,mul_comm t,one_mul]
      omega⟩,⟨i.val%d,Nat.mod_lt _ hd⟩)
  have hi : Function.Injective f := by
    intro i j h
    have ha : i.val / d = j.val / d := congrArg Fin.val (congrArg Prod.fst h)
    have hb : i.val % d = j.val % d := congrArg Fin.val (congrArg Prod.snd h)
    apply Fin.ext
    have hc := Nat.div_add_mod i.val d
    rw [ha,hb,Nat.div_add_mod] at hc
    exact hc.symm
  calc
    _ ≤ ∑ p : Fin (t+1) × Fin d, 2 ^ (p.1.val+1) :=
      Finset.sum_le_sum_of_injOn f hi.injOn (Finset.subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    _ = d * ∑ i : Fin (t+1), 2 ^ (i.val+1) := by
      rw [sum_prod_type,Finset.mul_sum]
      simp
    _ ≤ _ := by
      rw [show 4*d*2^t = d*(4*2^t) by ring]
      exact Nat.mul_le_mul_left _ (series t)

lemma square_growth (t : ℕ) : t^2 ≤ 2*2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases h : t < 3
    · have e : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases e with rfl|rfl|rfl <;> decide
    rw [pow_succ 2]
    nlinarith only [ih,Nat.mul_le_mul (show 3 ≤ t by omega) (show 3 ≤ t by omega),
      Nat.mul_le_mul_left t (show 3 ≤ t by omega),show 3 ≤ t by omega]

namespace Network
variable (C X B J : Type) [Fintype C] [Fintype X] [Fintype B] [Fintype J]

def factor (E d : ℕ) :=
  card Arm * card J * d * card (Mode (Name C B E) → C)

lemma count_control (E d t : ℕ) :
    card (Control C B J E (d*t)) = factor C B J E d * t := by
  simp only [Control,Ctrl,Digit,card_prod,card_fin,factor]
  ring

lemma count_wires (E d t : ℕ) :
    card (Edge C B J E (d*t)) ≤ factor C B J E d ^ 2 * (2*2^t) := by
  calc
    _ ≤ card (Control C B J E (d*t) × Control C B J E (d*t)) :=
      card_subtype_le _
    _ = factor C B J E d ^ 2 * t ^ 2 := by rw [card_prod,count_control]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (square_growth t)

lemma count_single (E d t : ℕ) :
    card (Single C X B J E (d*t)) ≤
      (factor C B J E d + 2 * factor C B J E d ^ 2 * card X) * 2^t := by
  rw [card_sum,count_control,card_prod]
  have hw := count_wires C B J E d t
  have ht : t ≤ 2^t := Nat.lt_two_pow_self.le
  nlinarith only [Nat.mul_le_mul_left (factor C B J E d) ht,Nat.mul_le_mul_right (card X) hw]

lemma total (E d t M : ℕ) (hd : 0 < d) :
    (∑ b : Batch C B J E (d*t), span d M b) ≤
      (4 * factor C B J E d ^ 2 * card B + 12 * card (Forest C B E) * d) * (M*2^t) := by
  have h₁ : (∑ b : Edge C B J E (d*t) × B, span d M (.inl b)) =
      card (Edge C B J E (d*t)) * card B * (M*2) := by
    simp [span,depth,card_prod]
  have h₂ : (∑ b : Forest C B E × Branch.Level (d*t),
      span d M (Sum.inr b : Batch C B J E (d*t))) =
      card (Forest C B E) * (3*M*∑ i : Fin (d*t+1), 2^(i.val/d+1)) := by
    rw [sum_prod_type]
    simp only [span,depth,Branch.Level,sum_prod_type,Finset.sum_const,
      Finset.card_univ,card_option,card_bool,smul_eq_mul]
    simp only [←mul_assoc,←Finset.mul_sum]
  rw [sum_sum_type,h₁,h₂]
  have hw := count_wires C B J E d t
  have ht := levels d t hd
  nlinarith only [Nat.mul_le_mul_right (card B * (M*2)) hw,
    Nat.mul_le_mul_left (card (Forest C B E)*(3*M)) ht]

end Network
end CriticalSets
