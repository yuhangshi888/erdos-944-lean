import CriticalSets.Signs

/-! A suspension step for the discrete antipodal-cover argument. -/
noncomputable section
namespace CriticalSets.Cube
open scoped Classical

variable {V W B : Type*}
variable {R : V → V → Prop} {S : W → W → Prop} {a : V → V} {b : W → W}
variable {n : ℕ}

def both (a : V → V) (T : Co V → K) (f : Co V) : K := T f + T (pull a f)

structure Frame (R : V → V → Prop) (a : V → V) (n : ℕ) (B : Type*) [Fintype B] where
  t : Co V → K
  add : ∀ f g, t (f+g) = t f + t g
  support : ∀ f g, (∀ l, l.length = n → NearList R l → f l = g l) → t f = t g
  closed : ∀ f, both a t (D f) = 0
  index : ∀ (c : V → Sign B), (∀ x, c (a x) = opp (c x)) →
    (∀ x y, R x y → Compatible (c x) (c y)) → both a t (pull c (side n)) = 1

structure Suspension (R : V → V → Prop) (a : V → V) (S : W → W → Prop) (b : W → W) where
  steps : ℕ
  u : ℕ → V → W
  equator : ∀ x, b (u 0 x) = u 0 (a x)
  close : ∀ x y, R x y → S (u 0 x) (u 0 y)
  path : ∀ i < steps, ∀ x y, R x y → ∀ j k, i ≤ j → j ≤ i+1 → i ≤ k → k ≤ i+1 →
    S (u j x) (u k y)
  pole : ∀ x y, u steps x = u steps y

variable [Fintype B]

def base (B : Type*) [Fintype B] (a : V → V) (R : V → V → Prop)
    (x : V) (hx : R x x) : Frame R a 1 B where
  t f := f [x]
  add _ _ := rfl
  support _ _ h := h [x] rfl (by simpa [NearList] using hx)
  closed f := by simp [both, D, pull, dbl]
  index c flip near := by
    have h := side_id 0 (l := [c x])
      (show NearList Compatible [c x] by simpa [NearList] using near x x hx)
    simpa only [both, pull, List.map_singleton, flip, D, side, add_zero, ite_true] using h

namespace Frame

variable (T : Frame R a n B)

lemma both_add (f g : Co V) :
    both a T.t (f+g) = both a T.t f + both a T.t g := by
  rw [both, both, both, pull_add, T.add, T.add]
  abel

lemma zero : T.t 0 = 0 := by
  have h := T.add 0 0
  rw [zero_add, dbl] at h
  exact h

lemma both_local (ha : ∀ x y, R x y → R (a x) (a y)) (f g : Co V)
    (h : ∀ l : List V, l.length = n → NearList R l → f l = g l) :
    both a T.t f = both a T.t g := by
  rw [both, both, T.support f g h]
  congr 1
  apply T.support
  intro l hl hr
  exact h _ (by simpa using hl) (hr.map ha)

include T in
theorem lower (ha : ∀ x y, R x y → R (a x) (a y))
    (c : V → Sign B) (hflip : ∀ x, c (a x) = opp (c x))
    (hnear : ∀ x y, R x y → Compatible (c x) (c y)) :
    n ≤ Fintype.card B := by
  by_contra! h
  have hzero : both a T.t (pull c (side n)) = both a T.t 0 := by
    apply T.both_local ha
    intro l hl hc
    exact side_overflow (hc.map hnear) (by simpa [hl] using h) n
  rw [T.index c hflip hnear] at hzero
  simp [both, show pull a (0 : Co V) = 0 from rfl, T.zero] at hzero

variable (P : Suspension R a S b)

def up (F : Co W) : K :=
  ∑ i ∈ Finset.range P.steps, both a T.t (prism (P.u i) (P.u (i+1)) F)

lemma up_add (f g : Co W) : T.up P (f+g) = T.up P f + T.up P g := by
  unfold up
  simp only [prism_add, T.both_add, Finset.sum_add_distrib]

private lemma telescope (h : ℕ → K) (l : ℕ) :
    ∑ i ∈ Finset.range l, (h i + h (i+1)) = h 0 + h l := by
  induction l with
  | zero => simp [dbl]
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, add_assoc, ← add_assoc (h l), dbl, zero_add]

lemma up_D (f : Co W) : T.up P (D f) = both a T.t (pull (P.u 0) f) := by
  unfold up
  simp only [prism_D, T.both_add, T.closed, add_zero]
  have hp : pull a (pull (P.u P.steps) f) = pull (P.u P.steps) f := by
    funext l
    have he : P.u P.steps ∘ a = P.u P.steps := funext (fun x => P.pole (a x) x)
    simp [pull, he]
  rw [telescope (fun i => both a T.t (pull (P.u i) f))]
  simp only [both, hp, dbl, add_zero]

lemma up_local (ha : ∀ x y, R x y → R (a x) (a y))
    (f g : Co W) (h : ∀ l : List W, l.length = n+1 → NearList S l → f l = g l) :
    T.up P f = T.up P g := by
  apply Finset.sum_congr rfl
  intro i hi
  apply T.both_local ha
  intro l hl hr
  apply prism_local
  intro s hs hz
  apply h s (hs.trans (by rw [hl]))
  intro x hx y hy
  obtain ⟨v,hv,ex⟩ := hz x hx
  obtain ⟨w,hw,ey⟩ := hz y hy
  have hb := P.path i (Finset.mem_range.mp hi) v w (hr v hv w hw)
  rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> exact hb _ _ (by omega) (by omega) (by omega) (by omega)

def extend (inv : Function.Involutive a) (ha : ∀ x y, R x y → R (a x) (a y)) : Frame S b (n+1) B where
  t := T.up P
  add := T.up_add P
  support := T.up_local P ha
  closed f := by
    rw [both, pull_D, T.up_D, T.up_D]
    have he : pull (P.u 0) (pull b f) = pull a (pull (P.u 0) f) := by
      funext l
      simp [pull, show b ∘ P.u 0 = P.u 0 ∘ a from funext P.equator]
    rw [he]
    have hinv : pull a (pull a (pull (P.u 0) f)) = pull (P.u 0) f := by
      funext l
      simp only [pull, List.map_map]
      have ht : P.u 0 ∘ a ∘ a = P.u 0 := by funext x; simp [inv x]
      rw [ht]
    simp only [both, hinv]
    rw [add_comm (T.t (pull a _)), dbl]
  index c flip near := by
    rw [both, ← T.up_add]
    have he : T.up P (pull c (side (n+1)) + pull b (pull c (side (n+1)))) =
        T.up P (D (pull c (side n))) := by
      apply T.up_local P ha
      intro l _ hs
      rw [← pull_D]
      have hh := side_id n (hs.map near)
      simpa [pull, show c ∘ b = opp ∘ c from funext flip] using hh
    rw [he, T.up_D]
    have h' : pull (P.u 0) (pull c (side n)) = pull (c ∘ P.u 0) (side n) := by
      funext l; simp [pull]
    rw [h']
    apply T.index
    · intro x
      simp only [Function.comp_apply, ← P.equator, flip]
    · exact fun x y h => near _ _ (P.close x y h)

end Frame
end CriticalSets.Cube
