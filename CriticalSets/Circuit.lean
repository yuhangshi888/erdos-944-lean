import CriticalSets.AllColors
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

variable {S G E F : Type}

/-- The coordinate chart. Lines and ordinary grids receive the logical
vertices. The remaining names are occupied by individual vertices. -/
structure Chart (C U B : Type) where
  target : U → Target C U
  plan : Flag U → Option B
  line : Tag C B → U
  grid : Tag C B → U
  lineThin : ∀ t, (target (line t)).thin
  gridWide : ∀ t, ¬(target (grid t)).thin
  lineT : ∀ t, (target (line t)).t = t.t ∘ plan
  gridT : ∀ t, (target (grid t)).t = t.t ∘ plan
  lineI : ∀ t, (target (line t)).i = t.i
  gridI : ∀ t, (target (grid t)).i = t.i
  lineP : ∀ t, (target (line t)).p = t.p
  gridP : ∀ t, (target (grid t)).p = t.p
  linePair : ∀ t, (target (line t)).pair = t.pair
  gridPair : ∀ t, (target (grid t)).pair = t.pair
  gridZ : ∀ t, (target (grid t)).z = t.z
  gridPlan : ∀ t, plan (.inl (grid t)) = t.plan
  good : ∀ u, (target u).t (.inl u) ≠ (target u).z

abbrev Port (C U : Type) (n h r : ℕ) := Cell n × Arm × U × Cell r × C × Word h

structure Row (C U J : Type) (n h r : ℕ) extends Input U J n h where
  layer : Cell r
  pick : Port C U n h r → Bool
namespace Row
variable (w : Row C U J n h r)
def role (i : Arm) := i - w.a
def atCell (c : Cell n) := flag w.c c w.u
def alter (p : Port C U n h r → Bool) := {w with pick := p}
def moving (c : Cell n) (i : Arm) (b : U) := w.role i = 1 ∧ w.atCell c = .inl b

def follows (D : Chart C U B) (c : Cell n) (i : Arm) (t : Tag C B) (z : C) :=
  (w.role i = 1 → z = t.t (D.plan (w.atCell c))) ∧
  (w.role i = 2 → z = t.i) ∧ (w.role i = 3 → z ≠ t.p)
end Row

def short (a b : ℕ) := a ≤ b + 1 ∧ b ≤ a + 1
def close (x y : Node h) := x = y ∨ ∃ s : Fork h,
  (x = Branch.prev s ∧ y = Branch.next s) ∨ (y = Branch.prev s ∧ x = Branch.next s)

def compress (R : ℕ) (x : Node h) : Bank h R :=
  ⟨x.1,⟨(Fintype.equivFinOfCardEq (word_count x.1.val) x.2).val / R,by
    apply Nat.lt_succ_of_le; exact Nat.div_le_div_right (Nat.le_sub_one_of_lt (Fin.isLt _))⟩⟩
def localTo (c d : Cell n) (x y : Bank h R) :=
  (c = d ∧ short x.1.val y.1.val ∧ short x.2.val y.2.val) ∨
  (advance c = d ∧ x = y)

def bucket (C : Type) [Fintype C] (h : ℕ) := if card C = 3 then h else 0
def rank [Fintype C] (_ : C → C) (i : Cell h) : Cell (bucket C h) :=
  ⟨if card C = 3 then i.val else 0,by unfold bucket; split <;> first | exact i.isLt | omega⟩

structure Circuit (C U B J S G E F : Type) (n h R r : ℕ) where
  sc : S → Cell n
  sb : S → Bank h R
  sf : S → E
  si : S → Arm
  st : S → Tag C B
  gc : G → Cell n
  gl : G → Cell r
  gx : G → Node h
  gf : G → F
  gi : G → Arm
  gt : G → Tag C B
  single : Row C U J n h r → S → C
  group : Row C U J n h r → G → C
  emit : Port C U n h r → G

namespace Circuit
variable [Fintype C] (D : Chart C U B) (P : Palette C J)
    (A : Circuit C U B J S G E F n h R r)
def sKey (x : S) := (A.sf x, rank (id : C → C) (A.sb x).1)
def gKey (x : G) := (A.gf x, rank (id : C → C) (A.gx x).1)
def here (w : Row C U J n h r) (g : G) (z : C) :=
  A.group w g ≠ z ∧
    (w.moving (A.gc g) (A.gi g) (D.grid (A.gt g)) → z = (A.gt g).z)
def gs (g : G) (x : S) :=
  (∀ p, g = A.emit p → A.gi g = A.si x) ∧
  localTo (A.gc g) (A.sc x) (compress R (A.gx g)) (A.sb x) ∧
    ∀ w, A.here D w g (A.single w x)
def gg (g k : G) :=
  A.gi g = A.gi k ∧ A.gc g = A.gc k ∧ short (A.gl g).val (A.gl k).val ∧ close (A.gx g) (A.gx k) ∧
    ∀ w, A.here D w g (A.group w k) ∧ A.here D w k (A.group w g)

structure Sound : Prop where
  sInj : Function.Injective (fun x => (A.sc x,A.sb x,A.sf x))
  gInj : Function.Injective (fun x => (A.gc x,A.gl x,A.gx x,A.gf x))
  sFollows : ∀ w x, Row.follows w D (A.sc x) (A.si x) (A.st x) (A.single w x)
  gFollows : ∀ w g, Row.follows w D (A.gc g) (A.gi g) (A.gt g) (A.group w g)
  sFixed : ∀ (w : Row C U J n h r) p x, A.single (w.alter p) x = A.single w x
  gFixed : ∀ (w : Row C U J n h r) p g, w.role (A.gi g) = 0 →
    A.group (w.alter p) g = A.group w g
  sAvoid : ∀ (w : Row C U J n h r) x, w.role (A.si x) = 0 →
    ∃ b, ∀ y, A.sc x = A.sc y → A.sKey x = A.sKey y → A.single w y ≠ (A.st y).pair b
  gAvoid : ∀ (w : Row C U J n h r) g, w.role (A.gi g) = 0 →
    ∃ b, ∀ k, A.gc g = A.gc k → A.gKey g = A.gKey k → A.group w k ≠ (A.gt k).pair b
  eInj : Function.Injective A.emit
  port : ∀ p, A.gc (A.emit p) = p.1 ∧ A.gi (A.emit p) = p.2.1 ∧
    (A.gt (A.emit p)).z = (D.target p.2.2.1).i ∧
    ∀ plan, (A.gt (A.emit p)).t plan ≠ (D.target p.2.2.1).i
  send : ∀ (w : Row C U J n h r) c i u j z x, w.role i = 0 →
    A.group w (A.emit (c,i,u,j,z,x)) = signal P (D.target u) u z (w.atCell c) j w.layer w.l x
  middle : ∀ (w : Row C U J n h r) c i u j z x, w.role i = 2 →
    A.group w (A.emit (c,i,u,j,z,x)) = (D.target u).p
  before : ∀ (w : Row C U J n h r) c i u j z x, w.role i = 3 →
    A.group w (A.emit (c,i,u,j,z,x)) = (D.target u).pair (w.pick (c,i,u,j,z,x))
  force : ∀ (f : S → C) (g : G → C), (∀ y x, A.gs D y x → g y ≠ f x) →
    (∀ y z, A.gg D y z → g y ≠ g z) →
    ∃ (π : Equiv.Perm C) (c : Cell n) (i : Arm) (u : U) (j : Cell r) (l : Address J h),
      ((D.target u).thin → j = 0) ∧
      ∀ z, π (g (A.emit (c,i,u,j,z,l (axis P (D.target u) z)))) = z

end Circuit
end CriticalSets.Rail
