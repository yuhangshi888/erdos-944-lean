import CriticalSets.Scales
import CriticalSets.RegularNecessary
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

namespace Scale
variable {d k K h t D N e f : ℕ}

def power (k : ℕ) := (((k:ℝ)-2)/((k:ℝ)-3))
def big (d K : ℕ) := ((K:ℝ)^d)^((↑(d-1:ℕ) : ℝ)⁻¹)

lemma volume_bound (hd : 2 ≤ d) (hk : k = d+2) (hu : (2^h)^(d-1) ≤ K*s) :
    (↑((2^h)^d:ℕ) : ℝ) ≤ big d K * (s:ℝ)^(power k) := by
  let x := (2^h)^d
  have he : x^(d-1) ≤ K^d*s^d := by
    rw [← mul_pow]
    unfold x
    rw [← pow_mul,mul_comm d, pow_mul]
    exact Nat.pow_le_pow_left hu _
  let a := (↑(d-1:ℕ) : ℝ)⁻¹
  have ha : (0:ℝ) < ↑(d-1:ℕ) := Nat.cast_pos.mpr (by omega)
  have hb : (x:ℝ)^(d-1) ≤ (K:ℝ)^d*(s:ℝ)^d := by exact_mod_cast he
  have hr := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ a by unfold a; positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),show (↑(d-1:ℕ) : ℝ)*a = 1 from mul_inv_cancel₀ ha.ne',
    Real.rpow_one,←Real.rpow_natCast_mul (x:=(s:ℝ)) (by positivity)] at hr
  have eq : power k = (d:ℝ)*a := by
    rw [power,hk,Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv]
    unfold a
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    congr 2 <;> ring
  rw [eq]; exact hr

def rate (K : ℕ) : ℝ := ((K:ℝ)/Real.log 2 + 1) / Real.log 2 + 1

lemma wpos (k : ℕ) (hs : 0 < s) : 0 < Regular.weight k s := by
  rw [Regular.weight]
  split
  · exact Real.log_pos (by have : (1:ℝ) ≤ s := by exact_mod_cast hs
                           linarith)
  norm_num

lemma height_bound (_hd : 2 ≤ d) (hk : k = d+2) (hs : 0 < s) (hK : 0 < K)
    (hu : (2^h)^(d-1) ≤ K*s) :
    (heads d h : ℝ) ≤ rate K * Regular.weight k s := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 1 ≤ rate K := le_add_of_nonneg_left (by positivity)
  by_cases ht : d = 2
  swap
  · rw [Regular.weight,ite_eq_right (by omega : k ≠ 4),heads,ite_eq_right ht,
      Nat.cast_one,mul_one]
    exact hr
  rw [Regular.weight,ite_eq_left (by omega : k = 4),heads,ite_eq_left ht]
  have he : (2:ℝ)^(h+1) ≤ K * (2*(s:ℝ)) := by
    have hle := (Nat.le_self_pow (by omega : d-1 ≠ 0) (2^h)).trans hu
    exact_mod_cast (show (2:ℕ)^(h+1) ≤ K * (2*s) by rw [pow_succ]; linarith)
  have hg := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at hg
  have hm : Real.log 2 ≤ Real.log (2*s) := Real.log_le_log (by norm_num)
    (by have : (1:ℝ) ≤ s := by exact_mod_cast hs
        linarith)
  have h₁ : Real.log K ≤ (K:ℝ)/Real.log 2 * Real.log (2*s) := by
    have ha := Real.log_le_sub_one_of_pos (x:=(K:ℝ)) (by positivity)
    apply (ha.trans (sub_le_self _ (by norm_num))).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h₂ : ↑(h+1:ℕ) ≤ ((K:ℝ)/Real.log 2 + 1)/Real.log 2 * Real.log (2*s) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith
  exact h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hl.le.trans hm))

theorem thresholds (d e f t k : ℕ) (hd : 2 ≤ d) (hk : k = d+2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (s D N : ℕ), 0 < s →
      A*s ≤ D → A*((s:ℝ)^power k + D*Regular.weight k s) ≤ N →
      Fits d e f t s D N := by
  let K := ceiling d (offset d e f)
  let B := (orderK t : ℝ) * big d K
  let F := (orderK t : ℝ) * width e f * rate K
  let A := 1 + (baseD d e f : ℝ) + B + F
  have hK : 0 < K := by unfold K ceiling factor copies; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by unfold B big; positivity
  have hF : 0 ≤ F := by unfold F rate; positivity
  have hD : (baseD d e f:ℝ) ≤ A := by unfold A; linarith
  have hb : B ≤ A := by unfold A; linarith
  have hf : F ≤ A := by unfold A; linarith
  refine ⟨A,by unfold A; positivity,?_⟩
  intro s D N hs hdg hN
  have hg : (baseD d e f:ℝ)*s ≤ D :=
    (mul_le_mul_of_nonneg_right hD (by positivity)).trans hdg
  refine enough hd hs (by exact_mod_cast hg) (K:=K) rfl ?_
  intro h hu
  have hv := volume_bound hd hk hu
  have hw := height_bound hd hk hs hK hu
  have he : (orderK t:ℝ) * (↑((2^h)^d:ℕ) : ℝ) ≤ A * (s:ℝ)^power k := by
    apply (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (orderK t))).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hm : (orderK t:ℝ) * ((width e f:ℝ) * (heads d h:ℝ) * D) ≤
      A * ((D:ℝ)*Regular.weight k s) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hf (mul_nonneg (by positivity) (wpos k hs).le))
    unfold F
    linarith only [mul_le_mul_of_nonneg_left hw
      (show (0:ℝ) ≤ orderK t * (width e f:ℝ)*D by positivity)]
  have ht : (orderK t:ℝ) * ((width e f:ℝ) * (heads d h:ℝ) * D + ↑((2^h)^d:ℕ)) ≤ N := by
    rw [mul_add]
    rw [mul_add] at hN
    exact (add_le_add hm he).trans (by rwa [add_comm] at hN)
  exact_mod_cast ht

end Scale
end CriticalSets.Rail
