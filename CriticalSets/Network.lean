import CriticalSets.TreeColor
import CriticalSets.Profiles

/-! Combining the wire constraints and the trees. In the resulting
design the only colours not yet chosen are the pairs at the preceding
trees. -/

noncomputable section
namespace CriticalSets
open scoped Classical

abbrev Forest (C B : Type) (E : ℕ) := Arm × Name C B E × C
abbrev Single (C X B J : Type) (E h : ℕ) :=
  Control C B J E h ⊕ (Edge C B J E h × X)
abbrev GroupId (C B J : Type) (E h : ℕ) :=
  (Edge C B J E h × B) ⊕ (Forest C B E × Site h)
abbrev Batch (C B J : Type) (E h : ℕ) :=
  (Edge C B J E h × B) ⊕ (Forest C B E × Branch.Level h)

namespace Network
open Profiles

variable {C X B J : Type} {E h : ℕ}

def batch : GroupId C B J E h → Batch C B J E h
  | .inl b => .inl b
  | .inr (f,y) => .inr (f,Branch.level y)

def singleArm : Single C X B J E h → Arm
  | .inl x => x.1
  | .inr (e,_) => e.val.1.1

def groupArm : GroupId C B J E h → Arm
  | .inl (e,_) => e.val.1.1
  | .inr (f,_) => f.1

variable [Nonempty C] (P : Palette C J) (L : Link C X B)

def singleTag : Single C X B J E h → Tag C B
  | .inl x => ctag P x
  | .inr (e,x) => xtag P L e x

def groupTag : GroupId C B J E h → Tag C B
  | .inl (e,b) => btag P L e b
  | .inr (f,y) => Branch.tag P f.2.1 f.2.2 y

def singlePaint (w : Setting C B J E h) : Single C X B J E h → C
  | .inl x => w.read x
  | .inr (e,x) => (solution L e w).x x

def groupPaint (w : Setting C B J E h) : GroupId C B J E h → C
  | .inl (e,b) => (solution L e w).c b
  | .inr (f,y) => Branch.paint P f.2.1 f.2.2 w f.1 y

def design (E h : ℕ) : Design C B J E h (Single C X B J E h) (GroupId C B J E h) where
  so := singleArm
  go := groupArm
  st := singleTag P L
  gt := groupTag P L
  sc := singlePaint L
  gc := groupPaint P L
  emit i u c x := .inr ((i,u,c),.inl (Branch.leaf x))
  same g k := batch g = batch k

def fromWire (e : Edge C B J E h) : Bool ⊕ X → Single C X B J E h
  | .inl b => .inl (Ctrl.endpoint e b)
  | .inr x => .inr (e,x)

omit [Nonempty C] in
lemma pinColor (w : Setting C B J E h) (e : Edge C B J E h) (v : Bool ⊕ X) :
    singlePaint L w (fromWire e v) =
      Sum.elim (fun k => w.read (Ctrl.endpoint e k)) (solution L e w).x v := by
  cases v <;> rfl

lemma edgeGS (e : Edge C B J E h) (b : B) :
    (design P L E h).GS (.inl (e,b)) (fromWire e (L.pin b)) := by
  intro w
  change (design P L E h).Here w _ (singlePaint L w (fromWire e (L.pin b)))
  rw [pinColor]
  exact ⟨(solution L e w).ok.2 b, pin_free P L w e b⟩

lemma edgeGG (e : Edge C B J E h) {b b' : B} (he : L.edge b b') :
    (design P L E h).GG (.inl (e,b)) (.inl (e,b')) := by
  intro w
  have hn := (solution L e w).ok.1 b b' he
  exact ⟨⟨hn,fun h => adj_free P L w e h he⟩,
         ⟨hn.symm,fun h => adj_free P L w e h (L.symm he)⟩⟩

lemma treeGS (hh : 0 < h) (i : Arm) (u : Name C B E) (c r : C) (y : Site h) :
    (design P L E h).GS (.inr ((i,u,c),y)) (.inl (Branch.pin P u c hh i y r)) :=
  fun w => ⟨Branch.pin_ok P u c w hh i y r,
    fun hm => Branch.pin_target P u c w hh hm.1 y r⟩

lemma treeGG (i : Arm) (u : Name C B E) (c : C) (n : Node h) (s : Fork h)
    (hn : n = Branch.prev s ∨ n = Branch.next s) :
    (design P L E h).GG (.inr ((i,u,c),.inl n)) (.inr ((i,u,c),.inr s)) := by
  intro w
  have he := Branch.internal P u c w i n s hn
  exact ⟨⟨he,fun hm => (Branch.follows P u c w i (.inr s)).1 hm.1⟩,
         ⟨he.symm,fun hm => (Branch.follows P u c w i (.inl n)).1 hm.1⟩⟩

lemma align (w : Setting C B J E h) (g : GroupId C B J E h)
    (ha : w.role (groupArm g) = 0) :
    ∃ b, ∀ k, batch g = batch k → groupPaint P L w k ≠ (groupTag P L k).pair b := by
  cases g with
  | inl b =>
    obtain ⟨r,hr⟩ := Palette.avoid (groupTag P L (.inl b)).pair
      (groupPaint P L w (.inl b))
    refine ⟨r,?_⟩
    rintro (b'|⟨f,y⟩) he
    · have hb : b = b' := Sum.inl.inj he
      subst b'
      exact hr.symm
    · contradiction
  | inr p =>
    rcases p with ⟨⟨i,u,c⟩,y⟩
    obtain ⟨r,hr⟩ := Branch.avoids P u c w i ha y
    refine ⟨r,?_⟩
    rintro (b|⟨f,y'⟩) he
    · contradiction
    · obtain ⟨ef,el⟩ := Prod.mk.inj (Sum.inr.inj he :
        ((i,u,c),Branch.level y) = (f,Branch.level y'))
      subst f
      exact hr y' el

lemma wired (x : Single C X B J E h → C) (y : GroupId C B J E h → C)
    (ok : (design P L E h).Respect x y)
    (r s : Control C B J E h) (he : Ctrl.diff r s) : x (.inl r) ≠ x (.inl s) := by
  let e : Edge C B J E h := ⟨(r,s),he⟩
  let v := fun b => x (.inl (Ctrl.endpoint e b))
  let f := fun j => x (.inr (e,j))
  let g := fun b => y (.inl (e,b))
  have hq : L.Valid v f g := by
    refine ⟨fun _ _ h => ok.2 _ _ (edgeGG P L e h),?_⟩
    intro b
    have hh := ok.1 _ _ (edgeGS P L e b)
    have hid : ∀ j, x (fromWire e j) = Sum.elim v f j := by
      intro j; cases j <;> rfl
    rw [hid] at hh
    exact hh
  exact L.separate _ _ _ hq

variable [Fintype C] [Fintype B]

theorem valid (hq : 3 ≤ Fintype.card C) (E : ℕ) (hh : 0 < h) :
    (design P L E h).Valid P := by
  constructor
  · rintro w (x|⟨e,x⟩)
    · exact cfollow P w x
    · exact xfollow P L w e x
  · rintro w (⟨e,b⟩|⟨⟨i,u,c⟩,s⟩)
    · exact bfollow P L w e b
    · exact Branch.follows P u c w i s
  · rintro w pick (x|⟨e,x⟩) <;> rfl
  · rintro w pick (⟨e,b⟩|⟨⟨i,u,c⟩,s⟩) ha
    · rfl
    · change Branch.paint P u c (w.repick pick) i s = Branch.paint P u c w i s
      change w.role i = 0 at ha
      rw [Branch.paint_active _ _ _ w ha,Branch.paint_active _ _ _ (w.repick pick) (show (w.repick pick).role i = 0 from ha)]
      rfl
  · intros; rfl
  · intros; rfl
  · intro i u c x r
    exact P.left u.1.i u.1.i
  · intro w i u c x ha
    change Branch.paint P u c w i (.inl (Branch.leaf x)) = _
    rw [Branch.paint_active P u c w ha]
    exact Branch.output _ _ _ _ _ _
  · intro w i u c x hi
    exact (Branch.follows P u c w i (.inl (Branch.leaf x))).2.1 hi
  · intro w i u c x hp
    change Branch.paint P u c w i (.inl (Branch.leaf x)) = _
    rw [Branch.paint_last P u c w hp,Branch.precede,Branch.pad_leaf]
  · exact align P L
  · intro x y ok
    have : Nonempty (Name C B E) := ⟨defaultTag P⟩
    have : Nonempty (Digit J h) := ⟨P.j₀,⟨0,hh⟩⟩
    obtain ⟨π,a,u,f,he⟩ :=
      Ctrl.decode hq (fun s => x (.inl s)) (wired P L x y ok)
    let l : Address J h := fun j k => f (j,k)
    refine ⟨π,a,u,l,?_⟩
    intro c
    let F := fun t : Site h => π (y (.inr ((a,u,c),t)))
    apply Branch.force P u c hh l F
    · intro t
      apply Branch.forces_list P u c hh l a t (F t)
      let r := Branch.pin P u c hh a t (F t)
      have hp := π.injective.ne (ok.1 _ _ (treeGS P L hh a u c (F t) t))
      change F t ≠ π (x (.inl r)) at hp
      rw [he r] at hp
      exact hp
    · intro n s hn
      exact π.injective.ne (ok.2 _ _ (treeGG P L a u c n s hn))

end Network
end CriticalSets
