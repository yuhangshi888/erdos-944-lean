import CriticalSets.Growth
import CriticalSets.RegularLayer
import CriticalSets.RegularRobust

/-! The switches of adjacent cells communicate one bit, complemented on
the closing link. Within a cell the replicated tables share a choice.
Only replicas in a single column at the same depth share a digit. -/
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 2048
variable {U J C : Type} {n h R : ℕ}

abbrev Cell (n : ℕ) := Fin (n+1)
abbrev Flag (U : Type) := U ⊕ Bool
def flag (a c : Cell n) (u : U) : Flag U :=
  if c = a then .inl u else .inr (decide (a < c))

def first : Flag U → Bool := Sum.elim (fun _ => false) id
def last : Flag U → Bool := Sum.elim (fun _ => true) id

def advance (i : Cell n) : Cell n := if hi : i.val < n then ⟨i.val+1, by omega⟩ else 0
lemma adv_succ (i : Fin n) : advance i.castSucc = i.succ := by
  rw [advance,dite_eq_left (show i.castSucc.val < n from i.isLt)]; rfl
lemma adv_last (n : ℕ) : advance (Fin.last n) = 0 := by simp [advance]

def flip (i : Cell n) (b : Bool) := if i.val = n then !b else b

lemma seam (a c : Cell n) (u : U) :
    first (flag a (advance c) u) = flip c (last (flag a c u)) := by
  have h1 (i : Cell n) : first (flag a i u) = true ↔ a < i := by
    by_cases hi : i = a <;> simp [flag,hi,first]
  have h2 : last (flag a c u) = true ↔ a ≤ c := by
    by_cases hc : c = a
    · simp [flag,hc,last]
    simp [flag,hc,last,lt_iff_le_and_ne,Ne.symm hc]
  apply Bool.eq_iff_iff.mpr
  rw [h1,advance,flip]
  split_ifs <;> simp only [Bool.not_eq_true',← Bool.not_eq_true,h2,Fin.lt_def,Fin.le_def,Fin.val_zero] <;> omega

lemma switch {f : Cell n → Flag U}
    (hf : ∀ c, first (f (advance c)) = flip c (last (f c))) :
    ∃ c u, f c = .inl u := by
  by_contra! hn
  have same (c) : last (f c) = first (f c) := by
    cases he : f c with
    | inr => rfl
    | inl u => exact (hn c u he).elim
  have const (c : Cell n) : first (f c) = first (f 0) := by
    induction c using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← adv_succ,hf,flip,Fin.val_castSucc,ite_eq_right (ne_of_lt i.isLt),same,ih]
  have he := hf (Fin.last n)
  rw [adv_last,flip,Fin.val_last,ite_eq_left rfl,same,const (Fin.last n)] at he
  cases e : first (f 0) <;> simp [e] at he

abbrev Width (R i : ℕ) := Fin ((2^i-1) / R + 1)
abbrev Bank (h R : ℕ) := Σ l : Cell h, Width R l.val
abbrev Post (U J : Type) (n h R : ℕ) := Cell n × Bank h R × (U × J)
abbrev Key (C U : Type) := Ctrl C (Flag U) Unit
abbrev Cable (C U : Type) := Ctrl.Wire C (Flag U) Unit

def near (p t : Post U J n h R) : Prop :=
 (p.1 = t.1 ∧ ((p.2.1 = t.2.1) ∨
    (p.2.1.1 = t.2.1.1 ∧ p.2.1.2.val+1 = t.2.1.2.val) ∨
    (p.2.1.2.val = 0 ∧ t.2.1.2.val = 0 ∧ p.2.1.1.val+1 = t.2.1.1.val))) ∨
 (advance p.1 = t.1 ∧ p.2.1 = t.2.1)

structure Input (U J : Type) (n h : ℕ) where
  a : Arm
  c : Cell n
  u : U
  l : Address J h

def digit (w : Input U J n h) (p : Post U J n h R) : Bool :=
  if flag w.c p.1 w.u = .inl p.2.2.1 then
    if hi : p.2.1.1.val < h then w.l p.2.2.2 ⟨p.2.1.1.val,hi⟩ else false
  else false
def read (w : Input U J n h) (p : Post U J n h R) (x : Key C U) : C :=
  Ctrl.read x w.a (flag w.c p.1 w.u) (fun _ => digit w p)

def Joint (p t : Post U J n h R) (x y : Key C U) : Prop :=
  near p t ∧ ∀ w, read w p x = read w t y

def Respect (f : Post U J n h R → Key C U → C) : Prop :=
  ∀ p t x y z, Joint p t y z → Ctrl.diff x y → f p x ≠ f t z

lemma here (p : Post U J n h R) (x : Key C U) : Joint p p x x :=
  ⟨.inl ⟨rfl,.inl rfl⟩,fun _ => rfl⟩

variable [Fintype U] [Fintype C]
lemma equal_read {f : Post U J n h R → Key C U → C} (hf : Respect f)
    (hq : 3 ≤ card C) {p t : Post U J n h R} {x y : Key C U} (he : Joint p t x y) :
    f p x = f t y := by
  obtain ⟨π,a,u,b,h⟩ := Ctrl.decode hq (f p) (fun x y => hf p p x y y (here p y))
  by_contra hn
  let c := π (f t y)
  let z : Key C U := (x.1,(),fun s =>
    if c ≠ x.2.2 s then c else (other_two hq c c).choose)
  have hd : Ctrl.diff z x := by
    refine ⟨?_,fun a h u v g k => Ctrl.read_passive (x:=x) h u v g k⟩
    intro j v g
    change (if c ≠ Ctrl.read x j v g then c else _) ≠ Ctrl.read x j v g
    split
    · assumption
    · rename_i he'
      rw [← not_ne_iff.mp he']
      exact (other_two hq c c).choose_spec.1
  apply hf _ _ _ _ _ he hd
  apply π.injective
  rw [h]
  change (if c ≠ Ctrl.read x a u b then c else _) = c
  rw [← h,ite_eq_left (show c ≠ π (f p x) from π.injective.ne (Ne.symm hn))]

end CriticalSets.Rail
