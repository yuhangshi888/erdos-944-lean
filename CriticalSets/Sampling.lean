import CriticalSets.Rainbow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Direct counting of words, i.e. sampling with replacement.
All estimates are integral and explicit. -/

namespace CriticalSets
open Finset
open scoped Classical

variable {X C : Type*} [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C]

private lemma avoid_count (A : Finset X) (t : ℕ) :
    (∑ f : Fin t → X, if ∀ i, f i ∉ A then 1 else 0 : ℕ) =
      (Fintype.card X - A.card) ^ t := by
  rw [sum_boole, Nat.cast_id, ← Fintype.card_subtype, Fintype.card_congr
    (Equiv.subtypePiEquivPi (p := fun (_ : Fin t) (x : X) => x ∉ A))]
  change Fintype.card (Fin t → {x // x ∉ A}) = _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl (fun x => x ∈ A),
    Fintype.card_coe]

private lemma bernoulli_aux (r s t : ℕ) :
    r ^ (t+1) + (t+1) * s * r ^ t ≤ (r + s) ^ (t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ (r ^ (t+1) + (t+1) * s * r ^ t) * (r + s) := by
        rw [pow_succ _ (t+1), pow_succ _ t]
        nlinarith only [Nat.zero_le ((t+1)*s*s*r^t)]
      _ ≤ _ := by rw [pow_succ (r+s) (t+1)]; exact Nat.mul_le_mul_right _ ih

private lemma avoid_bound {n s t q : ℕ} (hn : 0 < n) (hs : s ≤ n)
    (ht : 4*q*n ≤ t*s) :
    4*q*(n-s)^t ≤ n^t := by
  have a := bernoulli_aux (n-s) s t
  rw [Nat.sub_add_cancel hs, pow_succ n t] at a
  apply Nat.le_of_mul_le_mul_left _ hn
  have b := Nat.mul_le_mul_right ((n-s)^t)
    (ht.trans (Nat.mul_le_mul_right s (Nat.le_succ t)))
  nlinarith only [a, b, Nat.zero_le ((n-s)^(t+1))]

/-- A counting lemma for punctured colourings. -/
private lemma sample_good (a : C) (c : X → X → C) (N : X → C → Finset X)
    (hcolor : ∀ v j x, x ∈ N v j → c v x = j)
    (hsep : ∀ u v, u ≠ v → ∀ j x, x ∈ N v j → x ≠ u → c u x ≠ c u v)
    {t : ℕ} (f : Fin t → X) :
    Fintype.card X ≤ t ^ (Fintype.card C - 1) + t +
      ∑ v, ∑ j, if ∀ i, f i ∉ N v j then 1 else 0 := by
  let S := univ.filter (fun v => (∀ i, f i ≠ v) ∧ ∀ j, ∃ i, f i ∈ N v j)
  have hb : ∀ (v : ↥S) (j : C), ∃ i, f i ∈ N v.val j :=
    fun v => (mem_filter.mp v.property).2.2
  choose g hg using hb
  let B : ↥S → Finset (Fin t) := fun v => univ.image (g v)
  let r : ↥S → Fin t → C := fun v i => c v.val (f i)
  have hrg : ∀ v j, r v (g v j) = j :=
    fun v j => hcolor _ _ _ (hg v j)
  have sz : ∀ v, (B v).card = Fintype.card C := by
    intro v
    have hi : Function.Injective (g v) := Function.LeftInverse.injective (hrg v)
    exact (card_image_of_injective _ hi).trans card_univ
  have hr : ∀ u v, Set.InjOn (r u) (B v) ↔ u = v := by
    intro u v
    constructor
    · intro hr'
      by_contra hne
      have hf : (B v).image (r u) = univ :=
        eq_univ_of_card _ (by rw [card_image_of_injOn hr', sz])
      obtain ⟨i, hi, he⟩ := mem_image.mp (show c u.val v.val ∈ (B v).image (r u)
        from hf.symm ▸ mem_univ _)
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact hsep u.val v.val (fun h => hne (Subtype.ext h)) j _ (hg v j)
        ((mem_filter.mp u.property).2.1 _) he
    · rintro rfl x hx y hy he
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      obtain ⟨l, _, rfl⟩ := mem_image.mp hy
      rw [hrg, hrg] at he
      exact congrArg (g u) he
  have hs := (rainbow_bound a r B sz hr).trans (Nat.choose_le_pow _ _)
  rw [Fintype.card_coe S, Fintype.card_fin] at hs
  let T := univ.image f
  have ht : T.card ≤ t := card_image_le.trans (by simp)
  have b : ∀ v : X, 1 ≤ (if v ∈ S then 1 else 0) + (if v ∈ T then 1 else 0) +
      ∑ j, if ∀ i, f i ∉ N v j then 1 else 0 := by
    intro v
    by_cases h₁ : v ∈ S
    · simp [h₁]; omega
    by_cases h₂ : v ∈ T
    · simp [h₂, h₁]
    have h₃ : ∀ i, f i ≠ v := fun i h => h₂ (mem_image.mpr ⟨_, mem_univ i, h⟩)
    have h₄ : ¬∀ j, ∃ i, f i ∈ N v j :=
      fun h => h₁ (mem_filter.mpr ⟨mem_univ _, h₃, h⟩)
    push Not at h₄
    obtain ⟨j, hj⟩ := h₄
    rw [ite_eq_right h₁, ite_eq_right h₂, zero_add, zero_add]
    exact le_trans (show (1:ℕ) ≤ if ∀ i, f i ∉ N v j then 1 else 0 by simp [hj])
      (single_le_sum (f := fun k => if ∀ i, f i ∉ N v k then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  have b' := sum_le_sum (s := univ) (fun x _ => b x)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, sum_add_distrib, sum_boole,
    Nat.cast_id, filter_mem_eq_inter, univ_inter] at b'
  simp only [sum_boole, Nat.cast_id]
  exact b'.trans (Nat.add_le_add_right (Nat.add_le_add hs ht) _)

/-- A quantitative upper bound on the minimum size of all neighbourhood
colour classes, with no real powers or implicit constants. -/
theorem sample_bound (a : C) (hq : 2 ≤ Fintype.card C) (c : X → X → C)
    (N : X → C → Finset X)
    (hcolor : ∀ v j x, x ∈ N v j → c v x = j)
    (hsep : ∀ u v, u ≠ v → ∀ j x, x ∈ N v j → x ≠ u → c u x ≠ c u v)
    {s : ℕ} (hs : 0 < s) (hsize : ∀ v j, s ≤ (N v j).card)
    (hn : 0 < Fintype.card X) :
    s ^ (Fintype.card C - 1) ≤
      4 * (4*Fintype.card C + 1) ^ (Fintype.card C - 1) *
        Fintype.card X ^ (Fintype.card C - 2) := by
  let n := Fintype.card X
  let q := Fintype.card C
  let d := q - 1
  let t := (4*q*n)/s + 1
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hn
  have hsn : s ≤ n := (hsize v₀ a).trans (card_le_univ _)
  have ht : 4*q*n ≤ t*s := le_of_lt ((Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _))
  have hu : t*s ≤ (4*q+1)*n := by
    have hm := Nat.mul_div_le (4*q*n) s
    unfold t
    nlinarith only [hm, hsn]
  have hzero := avoid_bound hn hsn ht
  have h₁ := sum_le_sum (s := univ) (fun f _ => sample_good a c N hcolor hsep (t := t) f)
  rw [sum_const, sum_add_distrib, sum_const, sum_comm] at h₁
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at h₁
  have h₂ : (∑ v, ∑ f : Fin t → X, ∑ j,
      if ∀ i, f i ∉ N v j then 1 else 0 : ℕ) ≤ n * (q * (n-s)^t) := by
    calc
      _ ≤ ∑ _v : X, ∑ _j : C, (n-s)^t := by
        apply sum_le_sum
        intro v _
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        rw [avoid_count]
        exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hsize v j) n) _
      _ = _ := by simp [n, q]
  have h₃ : n^t * n ≤ n^t * (t^d+t) + n*(q*(n-s)^t) :=
    h₁.trans (Nat.add_le_add_left h₂ _)
  have htpos : 0 < t := Nat.succ_pos _
  have hd : 1 ≤ d := Nat.le_sub_one_of_lt hq
  have htd : t ≤ t^d := by simpa using Nat.pow_le_pow_right htpos hd
  have hn' : 0 < n := hn
  have h₄ : n ≤ 4*t^d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t) hn')
    change 4 * q * (n-s)^t ≤ n^t at hzero
    nlinarith only [h₃, Nat.mul_le_mul_left n hzero, Nat.mul_le_mul_left (n^t) htd,
      Nat.zero_le ((n^t)*(t^d))]
  change s^d ≤ 4*(4*q+1)^d*n^(q-2)
  apply Nat.le_of_mul_le_mul_left _ hn'
  calc
    n*s^d ≤ 4*t^d*s^d := Nat.mul_le_mul_right _ h₄
    _ = 4*(t*s)^d := by rw [mul_pow]; ring
    _ ≤ 4*((4*q+1)*n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu d)
    _ = n*(4*(4*q+1)^d*n^(q-2)) := by
      rw [mul_pow, show n^d = n^(q-2)*n from by
        rw [← pow_succ, show q-2+1 = d by omega]]
      ring

end CriticalSets
