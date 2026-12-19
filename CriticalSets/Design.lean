import CriticalSets.Branch

/-! Interfaces separating internal colour constraints, addressing, and
the placement of the vertices. These are implemented in later modules. -/

noncomputable section
namespace CriticalSets
open scoped Classical
variable {C B J S G : Type} {E h : ℕ}

abbrev Picks (C B : Type) (E h : ℕ) := Name C B E → C → Word h → Bool

structure Setting (C B J : Type) (E h : ℕ) where
  a : Arm
  u : Name C B E
  l : Address J h
  pick : Picks C B E h

namespace Setting
variable (w : Setting C B J E h)

/-- Roles 0,1,2,3 are active, target, intermediate, preceding. -/
def role (i : Arm) := i - w.a

lemma role_self : w.role w.a = 0 := sub_self _
lemma role_zero {i : Arm} : w.role i = 0 ↔ i = w.a := sub_eq_zero

lemma role_next (i : Arm) : w.role (i+1) = w.role i + 1 := by
  unfold role; abel

def read (x : Ctrl C (Name C B E) (Digit J h)) := Ctrl.read x w.a w.u (bits w.l)

def repick (r : Picks C B E h) := { w with pick := r }

/-- A target group can vary if its array was selected. Single vertices
assigned to lines never need to vary. -/
def move (i : Arm) (t : Tag C B) := w.role i = 1 ∧ Name.grid t = w.u

def follows (i : Arm) (t : Tag C B) (c : C) : Prop :=
  (w.role i = 1 → c = t.t w.u.1.plan) ∧
  (w.role i = 2 → c = t.i) ∧ (w.role i = 3 → c ≠ t.p)

lemma plan {i : Arm} {t : Tag C B} (hm : w.move i t) : w.u.1.plan = t.plan := by
  rw [← hm.2]
  rfl

end Setting

lemma arms (x : Arm) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 :=
  (by decide : ∀ x : Arm, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) x

/-- S indexes individual controls and auxiliaries, G indexes groups.
The base colours are before any changes in the chosen array. -/
structure Design (C B J : Type) (E h : ℕ) (S G : Type) where
  so : S → Arm
  go : G → Arm
  st : S → Tag C B
  gt : G → Tag C B
  sc : Setting C B J E h → S → C
  gc : Setting C B J E h → G → C
  emit : Arm → Name C B E → C → Word h → G
  same : G → G → Prop

namespace Design
variable (D : Design C B J E h S G)

/-- Potential incidences are tested on all the prescribed settings.
When a group can move, every neighbour apart from incoming outputs
must use the specified base colour. -/
def Here (w : Setting C B J E h) (g : G) (y : C) :=
  D.gc w g ≠ y ∧ (w.move (D.go g) (D.gt g) → y = (D.gt g).z)

def GS (g : G) (s : S) := ∀ w, D.Here w g (D.sc w s)

def GG (g k : G) := ∀ w, D.Here w g (D.gc w k) ∧ D.Here w k (D.gc w g)

def Respect (x : S → C) (y : G → C) : Prop :=
  (∀ g s, D.GS g s → y g ≠ x s) ∧ (∀ g k, D.GG g k → y g ≠ y k)

/-- Conditions for the construction. They include the two different
directions: forcing in all proper assignments, and existence of the
specified settings. -/
structure Valid (P : Palette C J) : Prop where
  singles : ∀ (w : Setting C B J E h) s, w.follows (D.so s) (D.st s) (D.sc w s)
  groups : ∀ (w : Setting C B J E h) g, w.follows (D.go g) (D.gt g) (D.gc w g)
  fixedS : ∀ (w : Setting C B J E h) r s, D.sc (w.repick r) s = D.sc w s
  fixedG : ∀ (w : Setting C B J E h) r g, w.role (D.go g) = 0 → D.gc (w.repick r) g = D.gc w g
  emitted : ∀ i u c x, D.go (D.emit i u c x) = i
  buffer : ∀ i u c x, (D.gt (D.emit i u c x)).z = u.1.i
  bufferSafe : ∀ i u c x r, (D.gt (D.emit i u c x)).t r ≠ u.1.i
  sendA : ∀ (w : Setting C B J E h) i u c x, w.role i = 0 →
    D.gc w (D.emit i u c x) = Name.out P u c w.u w.l x
  sendI : ∀ (w : Setting C B J E h) i u c x, w.role i = 2 →
    D.gc w (D.emit i u c x) = u.1.p
  sendP : ∀ (w : Setting C B J E h) i u c x, w.role i = 3 →
    D.gc w (D.emit i u c x) = u.1.pair (w.pick u c x)
  avoids : ∀ (w : Setting C B J E h) g, w.role (D.go g) = 0 → ∃ b : Bool,
    ∀ k, D.same g k → D.gc w k ≠ (D.gt k).pair b
  force : ∀ x y, D.Respect x y →
    ∃ (π : Equiv.Perm C) (a : Arm) (u : Name C B E) (l : Address J h),
      ∀ c, π (y (D.emit a u c (l (Name.axis P u c)))) = c

end Design
end CriticalSets
