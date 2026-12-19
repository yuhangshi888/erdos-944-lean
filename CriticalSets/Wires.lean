import CriticalSets.Masks
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

variable (P : Palette C J) (D : Chart C U B) (L : Link C X B)
def keyInk (x : Key C U) : Ink C U B where
  i := x.1
  f a v b _ := Ctrl.read x a v (fun _ => b)
  fixed _ h _ _ _ _ _ := Ctrl.read_passive (x:=x) h _ _ _ _

namespace Cable
variable (e : Cable C U)

def endc (a : Arm) (v : Flag U) (b : Bool) (j : Bool) :=
  Ctrl.read (Ctrl.endpoint e j) a v (fun _ => b)
def sol (a : Arm) (v : Flag U) (b : Bool) (t : Option B) :=
  L.realize (endc e a v b) (Ctrl.ends_ne e a v (fun _ => b)) t

lemma same {a : Arm} (h : e.val.1.1 ≠ a) (v w : Flag U) (b d : Bool) (t : Option B) :
    (sol L e a v b t).x = (sol L e a w d t).x ∧ (sol L e a v b t).c = (sol L e a w d t).c := by
  have eq : endc e a v b = endc e a w d :=
    funext (fun i => Ctrl.ends_fixed e a h _ _ _ _ i)
  exact (show ∀ (p q : Bool → C) (hp : p false ≠ p true) (hq : q false ≠ q true),
    p = q → (L.realize p hp t).x = (L.realize q hq t).x ∧
    (L.realize p hp t).c = (L.realize q hq t).c from
    by rintro p q hp hq rfl; exact ⟨rfl,rfl⟩) _ _ _ _ eq

def aux (x : X) : Ink C U B where
  i := e.val.1.1
  f a v b t := (sol L e a v b t).x x
  fixed _ h v w b d t := congrFun (same L e h v w b d t).1 x

def main (k : B) : Ink C U B where
  i := e.val.1.1
  f a v b t := (sol L e a v b t).c k
  fixed _ h v w b d t := congrFun (same L e h v w b d t).2 k

def pinned (a : Arm) (v : Flag U) (b : Bool) (t : Option B) (k : B) :=
  Sum.elim (endc e a v b) (sol L e a v b t).x (L.pin k)

def label (u : U) (k : B) : Tag C B :=
  let t := ((main L e k).plain P u)
  ⟨some k,t.t,pinned L e (e.val.1.1-1) (.inr false) false (some k) k,
    t.i,t.p,t.pair,(sol L e _ _ _ _).ok.2 k⟩

def instruction (w : Row C U J n h r) (p : Post U J n h R) :=
  if w.role e.val.1.1 = 1 then D.plan (w.atCell p.1) else none

lemma baseEq (w : Row C U J n h r) (p : Post U J n h R) (k : B)
    (hm : w.moving p.1 e.val.1.1 (D.grid (label P L e p.2.2.1 k))) :
    pinned L e w.a (w.atCell p.1) (digit w.toInput p) (instruction D e w p) k =
      (label P L e p.2.2.1 k).z := by
  have hn : e.val.1.1 ≠ w.a := sub_ne_zero.mp
    (show w.role e.val.1.1 ≠ 0 by rw [hm.1]; decide)
  have ht : instruction D e w p = some k := by
    rw [instruction,ite_eq_left hm.1,hm.2,D.gridPlan]; rfl
  have he : e.val.1.1 - 1 = w.a := by rw [← hm.1,Row.role,sub_sub_cancel]
  change _ = pinned L e (e.val.1.1-1) (.inr false) false (some k) k
  have eq : endc e w.a (w.atCell p.1) (digit w.toInput p) = endc e w.a (.inr false) false :=
    funext (fun i => Ctrl.ends_fixed e _ hn _ _ _ _ i)
  rw [he,ht,pinned,pinned,(same L e hn _ (.inr false) _ false _).1,eq]

end Cable

def W.tip (w : W C U J n h R) (k : Bool) : SId C U J X n h R :=
  .inl (if k then (w.t,w.x) else (w.p,w.e.val.1))

def W.pin (w : W C U J n h R) (k : B) : SId C U J X n h R :=
  Sum.elim w.tip (fun x => .inr (w,x)) (L.pin k)

def ink : SId C U J X n h R → Ink C U B
  | .inl (_,x) => keyInk x
  | .inr (w,y) => Cable.aux L w.e y
def single (v : Row C U J n h r) (x : SId C U J X n h R) :=
  (ink L x).apply D v (sp x)
lemma key_read (v : Row C U J n h r) (p : Post U J n h R) (x : Key C U) :
    single D L v (.inl (p,x)) = read v.toInput p x := rfl

lemma W.pin_near (w : W C U J n h R) (k : B) :
    localTo w.p.1 (sp (w.pin L k)).1 w.p.2.1 (sp (w.pin L k)).2.1 := by
  have h := along (here w.p w.e.val.1).1
  rw [W.pin]
  cases L.pin k with
  | inl b => cases b; exact h; exact along w.joint.1
  | inr => exact h

lemma W.pin_read (v : Row C U J n h r) (w : W C U J n h R) (k : B) :
    single D L v (w.pin L k) =
    Cable.pinned L w.e v.a (v.atCell w.p.1) (digit v.toInput w.p)
      (Cable.instruction D w.e v w.p) k := by
  rw [W.pin,Cable.pinned]
  cases L.pin k with
  | inl b =>
    cases b
    · rfl
    · exact (w.joint.2 v.toInput).symm
  | inr => rfl

lemma W.free (v : Row C U J n h r) (w : W C U J n h R) (k y : B)
    (hm : v.moving w.p.1 w.e.val.1.1 (D.grid (Cable.label P L w.e w.p.2.2.1 k)))
    (he : L.edge k y) :
    (Cable.main L w.e y).apply D v w.p = (Cable.label P L w.e w.p.2.2.1 k).z := by
  rw [← Cable.baseEq P D L w.e v w.p k hm]
  exact (Cable.sol L w.e v.a (v.atCell w.p.1) (digit v.toInput w.p)
    (Cable.instruction D w.e v w.p)).vary k
    (by rw [Cable.instruction,ite_eq_left hm.1,hm.2,D.gridPlan]; rfl) y he

end CriticalSets.Rail
