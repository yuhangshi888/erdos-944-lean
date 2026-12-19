import CriticalSets.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The complete real-valued necessary bound of Theorem 1.2(i). -/
namespace CriticalSets.Regular
open SimpleGraph

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ}

theorem degree_log (hs : 0 < s) (hg : Qualifies G 3 s) :
    (G.minDegree : ℝ) * Real.log (2*s) ≤ 192 * Fintype.card V := by
  let n := Fintype.card V
  let D := G.minDegree
  have hD : 0 < D := lt_of_lt_of_le (by omega) (minimum_degree (by decide) hg)
  let t := 6*n/D
  have ht : (D:ℝ)*t ≤ 6*(n:ℝ) := by exact_mod_cast (Nat.mul_div_le (6*n) D)
  have hu : s ≤ 72 * 8^t := degree_bound hg hD le_rfl
  have hd : (D:ℝ) ≤ n := by exact_mod_cast G.minDegree_lt_card.le
  have hx : (s:ℝ) ≤ 72 * 8^t := by exact_mod_cast hu
  have hr : 2*(s:ℝ) ≤ 144 * 8^t := by linarith
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (x := 144) (by norm_num) (by positivity), Real.log_pow] at hh
  have h1 : Real.log 144 ≤ 144 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log 8 ≤ 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log (2*s) ≤ 144 + (t:ℝ)*8 := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t),Nat.cast_nonneg (α := ℝ) t]
  apply (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg D)).trans
  change _ ≤ 192 * (n:ℝ)
  linarith

noncomputable def weight (k s : ℕ) : ℝ :=
  if k = 4 then Real.log (2*s) else 1

theorem necessary (k : ℕ) (hk : 4 ≤ k) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X : Type} [Fintype X] [Nonempty X] (G : SimpleGraph X)
      [DecidableRel G.Adj] {s : ℕ}, 0 < s → Qualifies G (k-1) s →
      (k-1)*s ≤ G.minDegree ∧
      a * ((s:ℝ)^(((k:ℝ)-2)/((k:ℝ)-3)) + (G.minDegree:ℝ) * weight k s) ≤
        Fintype.card X := by
  let U := 4 * (4*(k-1)+1)^(k-2)
  let t := (↑(k-3 : ℕ) : ℝ)⁻¹
  have ht : 0 < t := by exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine ⟨((U:ℝ)^t + 192)⁻¹,by positivity,?_⟩
  intro X _ _ G _ s hs hg
  refine ⟨minimum_degree (by omega) hg,?_⟩
  rw [inv_mul_le_iff₀ (by positivity),add_mul]
  have hu : s^(k-2) ≤ U * Fintype.card X ^ (k-3) := by
    simpa only [Nat.sub_sub,U] using upper_bound (by omega) hg
  have hh : (s:ℝ)^(k-2) ≤ (U:ℝ) * (Fintype.card X:ℝ)^(k-3) := by exact_mod_cast hu
  have hb := Real.rpow_le_rpow (by positivity) hh ht.le
  have hk' : (↑(k-3 : ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (↑(k-3 : ℕ):ℝ) * t = 1 from mul_inv_cancel₀ hk',Real.rpow_one] at hb
  apply add_le_add _ _
  · rw [div_eq_mul_inv,← show (↑(k-2:ℕ):ℝ) = (k:ℝ)-2 by
          rw [Nat.cast_sub (by omega)]; norm_num,
        ← show (↑(k-3:ℕ):ℝ) = (k:ℝ)-3 by rw [Nat.cast_sub (by omega)]; norm_num]
    exact hb
  · by_cases he : k = 4
    · subst k
      exact degree_log hs hg
    · rw [weight,ite_eq_right he,mul_one]
      have hl : (G.minDegree:ℝ) ≤ Fintype.card X := by exact_mod_cast G.minDegree_lt_card.le
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
end CriticalSets.Regular
