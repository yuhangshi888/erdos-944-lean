import CriticalSets.Frame
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-! An explicit finite mesh suffices. No continuous topology or
antipodal-cover theorem is imported. -/

noncomputable section
namespace CriticalSets.Cube
open scoped Classical

abbrev Point (d : ℕ) := {x : Fin d → ℤ //
  (∀ i, -10 ≤ x i ∧ x i ≤ 10) ∧ (∃ i, x i = -10 ∨ x i = 10)}

variable {d : ℕ}

instance pointsFinite : Fintype (Point d) := by
  let f : Point d → Fin d → Fin 21 :=
    fun x i => ⟨(x.val i+10).toNat, by have := x.property.1 i; omega⟩
  apply Fintype.ofInjective f
  intro x y h
  apply Subtype.ext
  funext i
  have he := congrArg Fin.val (congrFun h i)
  change (x.val i+10).toNat = (y.val i+10).toNat at he
  have hx := x.property.1 i
  have hy := y.property.1 i
  omega

def neg (x : Point d) : Point d :=
  ⟨fun i => -x.val i, by
    refine ⟨fun i => ?_, ?_⟩
    · have := x.property.1 i
      dsimp; omega
    · obtain ⟨j,hj⟩ := x.property.2
      exact ⟨j, by dsimp; omega⟩⟩

lemma negInv : Function.Involutive (neg (d := d)) := by
  intro x; ext i; simp [neg]

def Close (x y : Point d) : Prop :=
  ∀ i, x.val i ≤ y.val i + 1 ∧ y.val i ≤ x.val i + 1

lemma close_refl (x : Point d) : Close x x := by
  intro i; omega

lemma close_neg (x y : Point d) (h : Close x y) : Close (neg x) (neg y) := by
  intro i
  have := h i
  dsimp [neg]
  omega

private def rad (t : ℕ) : ℤ := max 0 (min 10 (20-(t:ℤ)))
private def clip (t : ℕ) (y : ℤ) := max (-(rad t)) (min (rad t) y)

private lemma clip_zero (x : Point d) (i : Fin d) : clip 0 (x.val i) = x.val i := by
  have := x.property.1 i
  unfold clip rad
  omega

private def step (t : ℕ) (x : Point d) : Point (d+1) :=
  ⟨Fin.cons (α := fun _ => ℤ) (min 10 (t:ℤ)) (fun i => clip t (x.val i)), by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => rw [Fin.cons_zero]; omega
      | succ i => rw [Fin.cons_succ]; unfold clip rad; omega
    · by_cases h : t ≥ 10
      · refine ⟨0, Or.inr ?_⟩
        rw [Fin.cons_zero]; omega
      · obtain ⟨i,hi⟩ := x.property.2
        refine ⟨i.succ, ?_⟩
        rw [Fin.cons_succ]; unfold clip rad; omega⟩

private lemma step_near (x y : Point d) (h : Close x y)
    (a b : ℕ) (h₁ : a ≤ b+1) (h₂ : b ≤ a+1) : Close (step a x) (step b y) := by
  intro j
  cases j using Fin.cases with
  | zero => simp only [step, Fin.cons_zero]; omega
  | succ i =>
    have hs := h i
    have hr : rad a ≤ rad b + 1 ∧ rad b ≤ rad a + 1 := by unfold rad; omega
    simp only [step, Fin.cons_succ, clip]
    omega

def cone (d : ℕ) : Suspension (@Close d) neg (@Close (d+1)) neg where
  steps := 20
  u := step
  equator x := by
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => simp [neg, step]
    | succ i =>
      change -((step 0 x).val i.succ) = _
      simp only [step, Fin.cons_succ, clip_zero]
      rfl
  close x y h := step_near x y h _ _ (by omega) (by omega)
  path i _ x y h j k _ _ _ _ := step_near x y h j k (by omega) (by omega)
  pole x y := by
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => simp [step]
    | succ i => simp only [step, Fin.cons_succ, clip, rad]; omega

def meshFrame (B : Type*) [Fintype B] (d : ℕ) (hd : d > 0) : Frame (@Close d) neg d B := by
  induction d with
  | zero => exact (by omega : False).elim
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      have x : Point 1 := ⟨fun _ => 10, (by intro i; dsimp; omega), 0, Or.inr rfl⟩
      exact base B neg Close x (close_refl x)
    · exact (ih (by omega)).extend (cone d) negInv close_neg

def Across (x y : Point d) : Prop := Close x (neg y)

lemma across_symm {x y : Point d} (h : Across x y) : Across y x := by
  intro i
  have hx := h i
  dsimp [neg] at hx ⊢
  omega

/-- A monochromatic near-antipodal pair exists in every d-colouring. -/
theorem antipodal (hd : 0 < d) (p : Point d → Fin d) :
    ∃ x y, Across x y ∧ p x = p y := by
  by_contra! h
  have hn : ∀ x, p x ≠ p (neg x) := by
    intro x
    apply h
    rw [Across, negInv x]
    exact close_refl x
  let c : Point d → Sign (Fin (d-1)) := fun x =>
    (⟨min (p x).val (p (neg x)).val, by
      have hne := Fin.val_ne_of_ne (hn x)
      omega⟩, decide ((p x).val < (p (neg x)).val))
  have hf : ∀ x, c (neg x) = opp (c x) := by
    intro x
    have hx := Fin.val_ne_of_ne (hn x)
    apply Prod.ext
    · apply Fin.ext
      simp [c, opp, negInv x, min_comm]
    · simp only [c, opp, negInv x]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [hlt,not_lt.mpr hlt.le]
      · simp [hgt,not_lt.mpr hgt.le]
  have hc : ∀ x y, Close x y → Compatible (c x) (c y) := by
    intro x y he e
    have h1 : (p x).val ≠ (p (neg y)).val :=
      Fin.val_ne_of_ne (h x (neg y) (by rw [Across, negInv y]; exact he))
    have h2 : (p (neg x)).val ≠ (p y).val :=
      Fin.val_ne_of_ne (h (neg x) y (close_neg x y he))
    have heq := congrArg (fun t : Sign (Fin (d-1)) => t.1.val) e
    have heq' := congrArg Prod.snd e
    simp only [c, opp] at heq heq'
    by_cases ha : (p x).val < (p (neg x)).val <;>
      by_cases hb : (p y).val < (p (neg y)).val <;>
        first | omega | simp [ha,hb] at heq'
  have hh := (meshFrame (Fin (d-1)) d hd).lower close_neg c hf hc
  rw [Fintype.card_fin] at hh
  omega

end CriticalSets.Cube
