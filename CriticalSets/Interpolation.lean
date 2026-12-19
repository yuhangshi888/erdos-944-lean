import CriticalSets.Assembly

/-! Exact interpolation of orders, and the power law in integer form. -/

noncomputable section
namespace CriticalSets
open scoped Classical

def reserve (d : ℕ) := 4*(2^(d*d))

variable {d r A n T : ℕ}

lemma side_two (hd : 2 ≤ d) (hr : 0 < r) : 2 ≤ side d A r := by
  have h : 0 < d*(r+A) := by positivity
  exact (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) h)

lemma next_side (d A r : ℕ) :
    side d A (r+1) = 2^d * side d A r := by
  unfold side
  rw [←pow_add]
  congr 1
  ring

lemma overlap (hd : 2 ≤ d) (hr : 0 < r) :
    bottom d T (reserve d) (side d A (r+1)) ≤ top d T (reserve d) (side d A r) := by
  unfold bottom top reserve
  apply Nat.mul_le_mul_left
  have hp := Nat.le_self_pow (show d ≠ 0 by omega) (side d A (r+1))
  have h₂ := (side_two (A:=A) hd hr).trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  rw [next_side,mul_pow,←pow_mul] at hp ⊢
  have h₃ := Nat.mul_le_mul_left (2^(d*d)) h₂
  rw [mul_assoc 4]
  omega

theorem interval (hd : 2 ≤ d) (hT : 0 < T)
    (hn : bottom d T (reserve d) (side d A 1) ≤ n) :
    ∃ r, 0 < r ∧ bottom d T (reserve d) (side d A r) ≤ n ∧
      n ≤ top d T (reserve d) (side d A r) := by
  let f := fun k => top d T (reserve d) (side d A (k+1))
  have he : ∃ k, n ≤ f k := by
    refine ⟨n,?_⟩
    have h₁ : n ≤ d*(n+1+A) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h₂ : n ≤ side d A (n+1) := h₁.trans Nat.lt_two_pow_self.le
    exact le_trans (h₂.trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Nat.le_mul_of_pos_left _ hT)
  let k := Nat.find he
  refine ⟨k+1,by omega,?_,Nat.find_spec he⟩
  by_cases hk : k = 0
  · rw [hk]; exact hn
  have hp : f (k-1) < n := lt_of_not_ge (Nat.find_min he (show k-1 < k by omega))
  unfold f at hp
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
  exact (overlap hd (by omega : 0 < k)).trans hp.le

def scale (d T A : ℕ) := T*(reserve d+2)*(2^(d*A))^d
def cost (d T A : ℕ) := (scale d T A)^(d-1)*2^d

lemma order_bound (hd : 2 ≤ d)
    (hn : n ≤ top d T (reserve d) (side d A r)) :
    n ≤ scale d T A * (2^(d*r))^d := by
  have hp := Nat.le_self_pow (show d ≠ 0 by omega) (side d A r)
  have he : side d A r ^ d = (2^(d*A))^d * (2^(d*r))^d := by
    rw [side,←mul_pow,←pow_add]
    congr 2
    ring
  apply hn.trans
  unfold top scale
  rw [mul_assoc (T * _),←he,mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith only [hp]

lemma lower_power (hd : 2 ≤ d) (hr : 0 < r)
    (hn : n ≤ top d T (reserve d) (side d A r)) :
    n^(d-1) ≤ cost d T A * (copies d r ^ d - 1)^d := by
  have he : ((2^(d*r))^d)^(d-1) = (copies d r ^ d)^d := by
    unfold copies
    simp only [←pow_mul]
    congr 1
    ring
  have hm : 2 ≤ copies d r ^ d := by
    have h : 1 ≤ (d-1)*r := Nat.mul_pos (by omega) hr
    exact le_trans (show 2 ≤ copies d r from (show 2 ≤ (2:ℕ)^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow (by omega : d ≠ 0) _)
  apply (Nat.pow_le_pow_left (order_bound hd hn) (d-1)).trans
  rw [mul_pow,he,cost,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end CriticalSets
