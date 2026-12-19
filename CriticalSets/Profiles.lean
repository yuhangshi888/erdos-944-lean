import CriticalSets.Design

/-! Choosing colours of the internal vertices of all wire replacements.
A single instruction tells every replacement which of its groups to free. -/
noncomputable section
namespace CriticalSets
open scoped Classical

abbrev Control (C B J : Type) (E h : ℕ) := Ctrl C (Name C B E) (Digit J h)
abbrev Edge (C B J : Type) (E h : ℕ) := Ctrl.Wire C (Name C B E) (Digit J h)

namespace Profiles
variable {C X B J : Type} {E h : ℕ}

def standard (i j : Arm) (u : Name C B E) : Setting C B J E h :=
  ⟨i-j,u,fun _ _ => false,fun _ _ _ => false⟩

lemma active_eq (w : Setting C B J E h) {i j : Arm} (h : w.role i = j) :
    w.a = i - j := by
  rw [← h,Setting.role,sub_sub_cancel]

variable [Nonempty C] (P : Palette C J) (L : Link C X B)

def defaultTag : Name C B E :=
  let a := Classical.choice (inferInstance : Nonempty C)
  Name.line (Tag.basic P (fun _ => a) a a)

def cr (x : Control C B J E h) (j : Arm) : C :=
  (standard (J := J) (h := h) x.1 j (defaultTag P)).read x

def ctag (x : Control C B J E h) : Tag C B :=
  Tag.basic P (fun _ => cr P x 1) (cr P x 2) (cr P x 3)

lemma cr_eq (w : Setting C B J E h) (x : Control C B J E h)
    {j : Arm} (he : w.role x.1 = j) (hj : j ≠ 0) : w.read x = cr P x j := by
  have hn : x.1 ≠ w.a := mt w.role_zero.mpr (he ▸ hj)
  have eq := active_eq w he
  unfold cr Setting.read
  simp only [standard, ← eq]
  apply Ctrl.read_passive hn

lemma cfollow (w : Setting C B J E h) (x : Control C B J E h) :
    w.follows x.1 (ctag P x) (w.read x) := by
  refine ⟨fun ht => cr_eq P w x ht (by decide), fun hi => cr_eq P w x hi (by decide),?_⟩
  intro hp
  rw [cr_eq P w x hp (by decide)]
  exact (P.left _ _).symm

def paint (e : Edge C B J E h) (w : Setting C B J E h) (r : Option B) :
    L.State (fun b => w.read (Ctrl.endpoint e b)) r :=
  L.realize _ (Ctrl.ends_ne e w.a w.u (bits w.l)) _

def solution (e : Edge C B J E h) (w : Setting C B J E h) :=
  paint L e w (if w.role e.val.1.1 = 1 then w.u.1.plan else none)

def refSetting (e : Edge C B J E h) (j : Arm) : Setting C B J E h :=
  standard e.val.1.1 j (defaultTag P)

def template (e : Edge C B J E h) (j : Arm) (r : Option B) :=
  paint L e (refSetting P e j) r

def base (e : Edge C B J E h) (b : B) :=
  let o := template P L e 1 (some b)
  Sum.elim (fun k => (refSetting P e 1).read (Ctrl.endpoint e k)) o.x (L.pin b)

def xtag (e : Edge C B J E h) (x : X) : Tag C B :=
  Tag.basic P (fun t => (template P L e 1 t).x x)
    ((template P L e 2 none).x x) ((template P L e 3 none).x x)

def btag (e : Edge C B J E h) (b : B) : Tag C B :=
  let t := fun r => (template P L e 1 r).c b
  let g := Tag.basic P t ((template P L e 2 none).c b) ((template P L e 3 none).c b)
  ⟨some b,t,base P L e b,g.i,g.p,g.pair,(template P L e 1 (some b)).ok.2 b⟩

lemma refEq (w : Setting C B J E h) (e : Edge C B J E h)
    {j : Arm} (he : w.role e.val.1.1 = j) (hj : j ≠ 0) :
    (fun b => w.read (Ctrl.endpoint e b)) =
    (fun b => (refSetting P e j).read (Ctrl.endpoint e b)) := by
  have hn : e.val.1.1 ≠ w.a := mt w.role_zero.mpr (he ▸ hj)
  have eq := active_eq w he
  funext b
  unfold Setting.read
  simp only [refSetting, standard, ← eq]
  exact Ctrl.ends_fixed e w.a hn _ _ _ _ b

lemma paintEq (w : Setting C B J E h) (e : Edge C B J E h)
    {j : Arm} (he : w.role e.val.1.1 = j) (hj : j ≠ 0) (r : Option B) :
    (paint L e w r).x = (template P L e j r).x ∧
    (paint L e w r).c = (template P L e j r).c := by
  have aux : ∀ (p q : Bool → C) (hp : p false ≠ p true) (hq : q false ≠ q true),
      p = q → (L.realize p hp r).x = (L.realize q hq r).x ∧
      (L.realize p hp r).c = (L.realize q hq r).c := by
    rintro p q hp hq rfl
    exact ⟨rfl,rfl⟩
  let v := refSetting P e j
  exact aux _ _ (Ctrl.ends_ne e w.a w.u (bits w.l))
    (Ctrl.ends_ne e v.a v.u (bits v.l)) (refEq P w e he hj)

lemma xfollow (w : Setting C B J E h) (e : Edge C B J E h) (x : X) :
    w.follows e.val.1.1 (xtag P L e x) ((solution L e w).x x) := by
  unfold solution
  refine ⟨fun ht => ?_,fun hi => ?_,fun hp => ?_⟩
  · rw [ite_eq_left ht,(paintEq P L w e ht (by decide) _).1]
    rfl
  · rw [ite_eq_right (show w.role e.val.1.1 ≠ 1 by rw [hi]; decide),
        (paintEq P L w e hi (by decide) _).1]
    rfl
  · rw [ite_eq_right (show w.role e.val.1.1 ≠ 1 by rw [hp]; decide),
        (paintEq P L w e hp (by decide) _).1]
    exact (P.left _ _).symm

lemma bfollow (w : Setting C B J E h) (e : Edge C B J E h) (b : B) :
    w.follows e.val.1.1 (btag P L e b) ((solution L e w).c b) := by
  unfold solution
  refine ⟨fun ht => ?_,fun hi => ?_,fun hp => ?_⟩
  · rw [ite_eq_left ht,(paintEq P L w e ht (by decide) _).2]
    rfl
  · rw [ite_eq_right (show w.role e.val.1.1 ≠ 1 by rw [hi]; decide),
        (paintEq P L w e hi (by decide) _).2]
    rfl
  · rw [ite_eq_right (show w.role e.val.1.1 ≠ 1 by rw [hp]; decide),
        (paintEq P L w e hp (by decide) _).2]
    exact (P.left _ _).symm

lemma pin_free (w : Setting C B J E h) (e : Edge C B J E h) (b : B)
    (hm : w.move e.val.1.1 (btag P L e b)) :
    Sum.elim (fun k => w.read (Ctrl.endpoint e k)) (solution L e w).x (L.pin b) =
      (btag P L e b).z := by
  have ht : w.u.1.plan = some b := w.plan hm
  unfold solution
  rw [ite_eq_left hm.1,ht,(paintEq P L w e hm.1 (by decide) _).1,
    refEq P w e hm.1 (by decide)]
  rfl

lemma adj_free (w : Setting C B J E h) (e : Edge C B J E h) {b y : B}
    (hm : w.move e.val.1.1 (btag P L e b)) (he : L.edge b y) :
    (solution L e w).c y = (btag P L e b).z := by
  rw [← pin_free P L w e b hm]
  exact (solution L e w).vary b
    ((ite_eq_left hm.1).trans (w.plan hm)) y he

end Profiles
end CriticalSets
