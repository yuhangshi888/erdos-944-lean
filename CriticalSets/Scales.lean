import CriticalSets.Build
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

namespace Scale
variable {d e f a b t D N : ℕ}

def load (d e f : ℕ) := 10*e + 24*f + 20*(8*(e+1))*f + 4*(d+1)
def offset (d e f : ℕ) := 8*(e+1) + f*(4*d) + 2*load d e f * width e f
def factor (d a : ℕ) := (2^(d*a))^(d-1)
def ceiling (d a : ℕ) := factor d a * (2 * (copies d 1)^d)

lemma small (hd : 2 ≤ d) (hs : 0 < s) :
    ∃ b, 2*s ≤ (copies d b)^d ∧ (copies d b)^d ≤ (2*(copies d 1)^d)*s := by
  have hex : ∃ b, 2*s ≤ (copies d b)^d := by
    refine ⟨2*s,?_⟩
    apply le_trans _ (Nat.le_self_pow (by omega : d ≠ 0) (copies d (2*s)))
    exact (Nat.le_mul_of_pos_left (2*s) (by omega : 0 < d-1)).trans Nat.lt_two_pow_self.le
  let b := Nat.find hex
  refine ⟨b,Nat.find_spec hex,?_⟩
  have hp : 0 < b := by
    by_contra! h
    have he : 2*s ≤ (copies d b)^d := Nat.find_spec hex
    simp [copies,show b = 0 by omega] at he; omega
  have hlt : (copies d (b-1))^d < 2*s :=
    lt_of_not_ge (Nat.find_min hex (show b-1 < b by omega))
  have he : copies d b = copies d (b-1)*copies d 1 := by
    rw [copies,copies,copies,← pow_add,← mul_add,Nat.sub_add_cancel hp]
  rw [he,mul_pow]
  exact (Nat.mul_le_mul_right _ hlt.le).trans_eq (by ring)

lemma factor_eq (d a b) : (side d a b)^(d-1) = factor d a * (copies d b)^d := by
  simp only [side,factor,copies,← pow_mul,← pow_add]
  congr 1; ring

lemma envelope (hd : 2 ≤ d) (h : 2*s ≤ (copies d b)^d)
    (hu : (copies d b)^d ≤ 2*(copies d 1)^d*s)
    (ha : 2 * load d e f * width e f ≤ a) :
    2 * load d e f * width e f * s ≤ (side d a b)^(d-1) ∧
    (side d a b)^(d-1) ≤ ceiling d a * s := by
  rw [factor_eq,ceiling]
  have hb : a ≤ factor d a :=
    ((Nat.le_mul_of_pos_left a (by omega : 0 < d)).trans Nat.lt_two_pow_self.le).trans
      (Nat.le_self_pow (by omega : d-1 ≠ 0) _)
  exact ⟨Nat.mul_le_mul (ha.trans hb) (by omega), (Nat.mul_le_mul_left _ hu).trans_eq (by ring)⟩

lemma cap_bound (hs : 0 < s) :
    cap (d+1) d e f (8*(e+1)) h r s ≤
      load d e f*(r+1)*s + (2^h)^(d-1) := by
  have h1 : 1 ≤ (r+1)*s := Nat.mul_pos (Nat.succ_pos _) hs
  have h2 : s ≤ (r+1)*s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold cap load
  linarith only [Nat.mul_le_mul_left (10*e) h1,Nat.mul_le_mul_left (24*f) h2,
    Nat.mul_le_mul_left (4*(d+1)) h2]

lemma layers {K W L H : ℕ} (hd : 2 ≤ d) (hl : 0 < L) (hh : H ≤ L)
    (hlo : 2*K*W*s ≤ L^(d-1)) (hu : 2*(K*s+L^(d-1)) ≤ D) :
    ∃ r : ℕ, K*(r+1)*s + L^(d-1) ≤ D ∧ W*H*D ≤ (r+1)*L^d ∧
      (r+1)*L^d ≤ W*H*D + L^d := by
  let r := W*H*D / L^d
  have hp : 0 < L^d := pow_pos hl _
  have he : r*L^d ≤ W*H*D := Nat.div_mul_le_self _ _
  have hx : W*H*D < r*L^d + L^d := Nat.lt_div_mul_add hp
  have h₁ : 2*K*s*(W*H) ≤ L^d := by
    have h := Nat.mul_le_mul hlo hh
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    exact le_trans (le_of_eq (by ring : 2*K*s*(W*H) = 2*K*W*s*H)) h
  have h₂ : 2*K*s*r ≤ D := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left _ he).trans
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right D h₁).trans_eq (Nat.mul_comm _ _)
  exact ⟨r,by linarith only [hu,h₂],by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩

def baseD (d e f : ℕ) := 2 * (load d e f + ceiling d (offset d e f))
def orderK (t : ℕ) := 126*t*63

theorem enough {K : ℕ} (hd : 2 ≤ d) (hs : 0 < s)
    (hD : baseD d e f * s ≤ D)
    (hk : ceiling d (offset d e f) = K)
    (hN : ∀ h, (2^h)^(d-1) ≤ K*s →
      orderK t * (width e f * heads d h * D + (2^h)^d) ≤ N) :
    Fits d e f t s D N := by
  let a := offset d e f
  have ha : slots d e f a := by unfold slots a offset; constructor <;> omega
  have hw : 2*load d e f*width e f ≤ a := by unfold a offset; omega
  obtain ⟨b,hb,hb'⟩ := small hd hs
  obtain ⟨hl,hu⟩ := envelope hd hb hb' hw
  let h := d*(b+a)
  have hh : heads d h ≤ 2^h := by
    unfold heads; split
    · exact Nat.lt_two_pow_self
    exact Nat.one_le_pow _ _ (by decide)
  have hq : 2*(load d e f*s+(2^h)^(d-1)) ≤ D := by
    apply le_trans _ hD
    change _ ≤ 2*(load d e f+ceiling d a)*s
    rw [mul_assoc,add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
  obtain ⟨r,hr,hv,hr'⟩ := layers hd (by positivity : 0 < 2^h) hh hl hq
  refine ⟨⟨a,b,r,ha,hb,(cap_bound hs).trans hr,hv,?_⟩⟩
  refine le_trans (le_of_eq (by unfold volume orderK; ring :
    126*t*(63*volume d h r) = orderK t*((r+1)*(2^h)^d))) ?_
  exact (Nat.mul_le_mul_left _ hr').trans (hN h (by rw [← hk]; exact hu))

end Scale
end CriticalSets.Rail
