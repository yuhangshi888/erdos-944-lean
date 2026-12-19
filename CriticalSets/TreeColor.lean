import CriticalSets.Design

/-! The four roles on a single tree. -/

noncomputable section
namespace CriticalSets.Branch
open scoped Classical
variable {C B J : Type} {E h : ℕ}

def pad (x : Node h) : Word h :=
  fun i => if hi : i.val < x.1.val then x.2 ⟨i.val,hi⟩ else false

@[simp] lemma pad_leaf (x : Word h) : pad (leaf x) = x := by
  funext i; simp [pad,leaf,i.isLt]

abbrev Level (h : ℕ) := Fin (h+1) × Option Bool
def level : Site h → Level h
  | .inl n => (n.1,none)
  | .inr s => (s.1.castSucc,some s.2.1)

variable (P : Palette C J) (u : Name C B E) (c : C)

def nodeTag : Tag C B :=
  ⟨none,fun _ => P.spare u.1.i u.1.i,u.1.i,u.1.p,P.away u.1.pair,
    Palette.twin (spare P u c) u.1.z (P.left _ _),P.left _ _⟩

def forkTag : Tag C B :=
  ⟨none,fun _ => u.1.i,P.spare u.1.i u.1.i,P.spare u.1.p u.1.p,u.1.pair false,
    Palette.twin (spare P u c) c (P.right _ _),(P.left _ _).symm⟩

def tag : Site h → Tag C B
  | .inl _ => nodeTag P u c
  | .inr _ => forkTag P u c

def precede (w : Setting C B J E h) : Site h → C
  | .inl n => u.1.pair (w.pick u c (pad n))
  | .inr _ => P.away u.1.pair

def paint (w : Setting C B J E h) (i : Arm) (y : Site h) : C :=
  if w.role i = 0 then active P u c w.u w.l y
  else if w.role i = 1 then (tag P u c y).t w.u.1.plan
  else if w.role i = 2 then (tag P u c y).i
  else precede P u c w y

lemma follows (w : Setting C B J E h) (i : Arm) (y : Site h) :
    w.follows i (tag P u c y) (paint P u c w i y) := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · simp [paint,e,show (1:Arm) ≠ 0 by decide]
  · simp [paint,e, show (2:Arm) ≠ 0 by decide,show (2:Arm) ≠ 1 by decide]
  · simp only [paint,e,ite_eq_right (show (3:Arm) ≠ 0 by decide),
      ite_eq_right (show (3:Arm) ≠ 1 by decide),ite_eq_right (show (3:Arm) ≠ 2 by decide)]
    cases y with
    | inl n => exact (P.away_ne _ _).symm
    | inr s => exact P.away_ne _ _

lemma paint_active (w : Setting C B J E h) {i : Arm} (ha : w.role i = 0) (y : Site h) :
    paint P u c w i y = active P u c w.u w.l y := by
  rw [paint,ite_eq_left ha]

lemma paint_last (w : Setting C B J E h) {i : Arm} (ha : w.role i = 3) (y : Site h) :
    paint P u c w i y = precede P u c w y := by
  simp only [paint,ha,ite_eq_right (show (3:Arm) ≠ 0 by decide),
    ite_eq_right (show (3:Arm) ≠ 1 by decide),ite_eq_right (show (3:Arm) ≠ 2 by decide)]

lemma internal (w : Setting C B J E h) (i : Arm) (n : Node h) (s : Fork h)
    (hn : n = prev s ∨ n = next s) :
    paint P u c w i (.inl n) ≠ paint P u c w i (.inr s) := by
  rcases arms (w.role i) with ha|ht|hi|hp
  · rw [paint_active _ _ _ _ ha,paint_active _ _ _ _ ha]
    exact node_fork P u c w.u w.l s n hn
  · rw [(follows P u c w i _).1 ht,(follows P u c w i _).1 ht]
    exact P.left _ _
  · rw [(follows P u c w i _).2.1 hi,(follows P u c w i _).2.1 hi]
    exact (P.left _ _).symm
  · rw [paint_last _ _ _ _ hp,paint_last _ _ _ _ hp]
    exact (P.away_ne _ _).symm

lemma avoids (w : Setting C B J E h) (i : Arm) (ha : w.role i = 0) (y : Site h) :
    ∃ b, ∀ y' : Site h, level y = level y' → paint P u c w i y' ≠ (tag P u c y').pair b := by
  cases y with
  | inl n =>
    by_cases hl : live u c w.u
    · refine ⟨false,?_⟩
      rintro (n'|s) he
      · rw [paint_active _ _ _ _ ha]
        change nodeColor P u c w.u w.l n' ≠ P.spare u.1.z c
        rw [nodeColor,ite_eq_left hl]
        split
        · exact (P.right _ _).symm
        · exact (P.left _ _).symm
      · simp [level] at he
    · obtain ⟨b,hb⟩ := Palette.avoid (nodeTag P u c).pair (Name.idle P u w.u)
      refine ⟨b,?_⟩
      rintro (n'|s) he
      · rw [paint_active _ _ _ _ ha]
        change nodeColor P u c w.u w.l n' ≠ _
        rw [nodeColor,ite_eq_right hl]
        exact hb.symm
      · simp [level] at he
  | inr s =>
    by_cases hl : live u c w.u
    · let x := pick P u c w.l
      refine ⟨if agrees x s then false else true,?_⟩
      rintro (n|s') he
      · simp [level] at he
      · have ht : agrees x s ↔ agrees x s' := by
          have h₁ := congrArg Prod.fst he
          have h₂ := congrArg Prod.snd he
          have h₃ := Fin.castSucc_inj.mp h₁
          have h₄ := Option.some.inj h₂
          unfold agrees
          rw [congrArg x h₃,h₄]
        rw [paint_active _ _ _ _ ha]
        change forkColor P u c w.u w.l s' ≠ _
        rw [forkColor,ite_eq_left hl]
        by_cases hx : agrees x s
        · rw [ite_eq_left hx,ite_eq_left (ht.mp hx)]
          change (if _ then _ else _) ≠ P.spare u.1.z c
          split
          · exact (P.left _ _).symm
          · exact (P.right _ _).symm
        · rw [ite_eq_right hx,ite_eq_right (mt ht.mpr hx)]
          exact P.right _ _
    · obtain ⟨b,hb⟩ := Palette.avoid (forkTag P u c).pair (idleSub P u w.u)
      refine ⟨b,?_⟩
      rintro (n|s') he
      · simp [level] at he
      · rw [paint_active _ _ _ _ ha]
        change forkColor P u c w.u w.l s' ≠ _
        rw [forkColor,ite_eq_right hl]
        exact hb.symm


/-- For every putative group colour r, one control excludes r whenever
r is outside the prescribed list. Pin colours are fixed in each of
the other three roles. -/
def request (y : Site h) (r : C) : Mode (Name C B E) → C
  | .inl (v,b) =>
    if list P u c y v b r then (forbidden P u c y v b).choose else r
  | .inr k =>
    if k.val = 1 then (tag P u c y).z
    else if k.val = 2 then P.spare (tag P u c y).i (tag P u c y).i
    else (tag P u c y).p

def pin (hh : 0 < h) (i : Arm) (y : Site h) (r : C) :
    Ctrl C (Name C B E) (Digit J h) :=
  (i,index P u c hh y,request P u c y r)

lemma pin_read (w : Setting C B J E h) (hh : 0 < h) {i : Arm} (ha : w.role i = 0)
    (y : Site h) (r : C) :
    w.read (pin P u c hh i y r) =
      request P u c y r (.inl (w.u,bits w.l (index P u c hh y))) := by
  have hi := w.role_zero.mp ha
  simp [Setting.read,Ctrl.read,pin,Ctrl.mode,hi]

lemma pin_rest (w : Setting C B J E h) (hh : 0 < h) {i : Arm} (ha : w.role i ≠ 0)
    (y : Site h) (r : C) :
    w.read (pin P u c hh i y r) =
      if w.role i = 1 then (tag P u c y).z
      else if w.role i = 2 then P.spare (tag P u c y).i (tag P u c y).i
      else (tag P u c y).p := by
  have hi : i ≠ w.a := mt w.role_zero.mpr ha
  simp [Setting.read,Ctrl.read,pin,Ctrl.mode,hi,request,Setting.role]
  rfl

lemma pin_target (w : Setting C B J E h) (hh : 0 < h) {i : Arm} (ht : w.role i = 1)
    (y : Site h) (r : C) :
    w.read (pin P u c hh i y r) = (tag P u c y).z := by
  rw [pin_rest _ _ _ _ _ (show w.role i ≠ 0 by rw [ht]; decide),ite_eq_left ht]

lemma pin_ok (w : Setting C B J E h) (hh : 0 < h) (i : Arm) (y : Site h) (r : C) :
    paint P u c w i y ≠ w.read (pin P u c hh i y r) := by
  rcases arms (w.role i) with ha|ht|hi|hp
  · rw [paint_active _ _ _ _ ha,pin_read _ _ _ _ _ ha,request]
    have hc := active_ok P u c hh w.u w.l y
    split
    · intro he
      rw [he] at hc
      exact (forbidden P u c y w.u _).choose_spec hc
    · rename_i hn
      intro he
      rw [he] at hc
      exact hn hc
  · rw [pin_target _ _ _ _ _ ht,(follows P u c w i y).1 ht]
    cases y <;> first | exact P.left _ _ | exact (P.left _ _).symm
  · rw [pin_rest _ _ _ _ _ (show w.role i ≠ 0 by rw [hi]; decide),
       ite_eq_right (show w.role i ≠ 1 by rw [hi]; decide),
       ite_eq_left hi,(follows P u c w i y).2.1 hi]
    exact (P.left _ _).symm
  · rw [pin_rest _ _ _ _ _ (show w.role i ≠ 0 by rw [hp]; decide),
       ite_eq_right (show w.role i ≠ 1 by rw [hp]; decide),
       ite_eq_right (show w.role i ≠ 2 by rw [hp]; decide)]
    exact (follows P u c w i y).2.2 hp

lemma forces_list (hh : 0 < h) (l : Address J h) (i : Arm)
    (y : Site h) (r : C)
    (ok : r ≠ Ctrl.read (pin P u c hh i y r) i u (bits l)) :
    list P u c y u (bits l (index P u c hh y)) r := by
  by_contra hn
  apply ok
  simp [Ctrl.read,Ctrl.mode,pin,request,hn]

end CriticalSets.Branch
