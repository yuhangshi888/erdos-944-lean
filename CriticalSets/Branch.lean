import CriticalSets.ArrayData

/-! Binary index selection. A subdivision imposes equality on a
matching pair of tree nodes. -/

noncomputable section
namespace CriticalSets
open scoped Classical

abbrev Node (h : ℕ) := Σ i : Fin (h+1), Word i.val
abbrev Fork (h : ℕ) := Σ i : Fin h, Bool × Word i.val
abbrev Site (h : ℕ) := Node h ⊕ Fork h

namespace Branch
variable {C B J : Type} {h E : ℕ}

/-- Prefixes are indexed by their length. -/
def pref (x : Word h) (i : Fin (h+1)) : Word i.val :=
  fun j => x ⟨j.val,by omega⟩

def atDepth (x : Word h) (i : Fin (h+1)) : Node h := ⟨i,pref x i⟩
def leaf (x : Word h) : Node h := ⟨Fin.last h,x⟩
def route (x : Word h) (i : Fin h) : Fork h := ⟨i,x i,pref x i.castSucc⟩

def prev (s : Fork h) : Node h := ⟨s.1.castSucc,s.2.2⟩
def next (s : Fork h) : Node h :=
  ⟨s.1.succ, Fin.snoc (α := fun _ => Bool) s.2.2 s.2.1⟩

def onPath (x : Word h) (y : Node h) : Prop := y.2 = pref x y.1
def agrees (x : Word h) (s : Fork h) : Prop := x s.1 = s.2.1

lemma pref_step (x : Word h) (i : Fin h) :
    pref x i.succ = Fin.snoc (α := fun _ => Bool) (pref x i.castSucc) (x i) := by
  funext j
  cases j using Fin.lastCases with
  | last => exact (Fin.snoc_last (α := fun _ : Fin (i.val+1) => Bool) (x i) (pref x i.castSucc)).symm
  | cast j => rw [Fin.snoc_castSucc]; rfl

lemma route_next (x : Word h) (i : Fin h) :
    next (route x i) = atDepth x i.succ := by
  unfold next route atDepth
  dsimp
  rw [pref_step]

lemma route_end (x : Word h) : atDepth x (Fin.last h) = leaf x := rfl

lemma matching_path (x : Word h) (s : Fork h) (hmatch : agrees x s) :
    onPath x (next s) ↔ onPath x (prev s) := by
  rcases s with ⟨i,b,w⟩
  change x i = b at hmatch
  change Fin.snoc (α := fun _ => Bool) w b = pref x i.succ ↔ w = pref x i.castSucc
  rw [pref_step,hmatch]
  constructor
  · intro he
    funext j
    simpa only [Fin.snoc_castSucc] using congrFun he j.castSucc
  · intro e; rw [e]

variable (P : Palette C J) (u : Name C B E) (c : C)

def pick (l : Address J h) : Word h := l (Name.axis P u c)
def live (v : Name C B E) : Prop := u = v ∧ c ≠ u.1.z
def spare : C := P.spare u.1.z c
def idleSub (v : Name C B E) : C :=
  P.spare (Name.idle P u v) (Name.idle P u v)

def nodeColor (v : Name C B E) (l : Address J h) (n : Node h) : C :=
  if live u c v then
    if onPath (pick P u c l) n then c else u.1.z
  else Name.idle P u v

def forkColor (v : Name C B E) (l : Address J h) (s : Fork h) : C :=
  if live u c v then
    if agrees (pick P u c l) s then
      if onPath (pick P u c l) (prev s) then u.1.z else c
    else spare P u c
  else idleSub P u v

def active (v : Name C B E) (l : Address J h) : Site h → C :=
  Sum.elim (nodeColor P u c v l) (forkColor P u c v l)

def list (y : Site h) (v : Name C B E) (digit : Bool) (r : C) : Prop :=
  if live u c v then
    match y with
    | .inl n => r = c ∨ (n.1.val ≠ 0 ∧ r = u.1.z)
    | .inr s => if digit = s.2.1 then r = c ∨ r = u.1.z else r = spare P u c
  else
    match y with
    | .inl _ => r = Name.idle P u v
    | .inr _ => r = idleSub P u v

def index (hh : 0 < h) : Site h → Digit J h
  | .inl _ => (P.j₀,⟨0,hh⟩)
  | .inr s => (Name.axis P u c,s.1)

theorem output (v : Name C B E) (l : Address J h) (x : Word h) :
    active P u c v l (.inl (leaf x)) = Name.out P u c v l x := by
  change nodeColor P u c v l (leaf x) = _
  have he : onPath (pick P u c l) (leaf x) ↔ x = l (Name.axis P u c) := Iff.rfl
  simp only [nodeColor,he,live,Name.out,Name.idle]
  by_cases hu : u = v
  · subst v; by_cases hc : c = u.1.z <;> simp [hc]
  · simp [hu]

lemma node_fork (v : Name C B E) (l : Address J h) (s : Fork h)
    (n : Node h) (hn : n = prev s ∨ n = next s) :
    nodeColor P u c v l n ≠ forkColor P u c v l s := by
  unfold nodeColor forkColor
  by_cases hl : live u c v
  · rw [ite_eq_left hl,ite_eq_left hl]
    by_cases hmatch : agrees (pick P u c l) s
    · rw [ite_eq_left hmatch]
      have hpath : onPath (pick P u c l) n ↔ onPath (pick P u c l) (prev s) := by
        rcases hn with rfl|rfl
        · rfl
        · exact matching_path _ _ hmatch
      simp only [hpath]
      split <;> first | exact hl.2 | exact hl.2.symm
    · rw [ite_eq_right hmatch]
      split
      · exact (P.right _ _).symm
      · exact (P.left _ _).symm
  · rw [ite_eq_right hl,ite_eq_right hl]
    exact (P.left _ _).symm

lemma active_ok (hh : 0 < h) (v : Name C B E) (l : Address J h) (y : Site h) :
    list P u c y v (bits l (index P u c hh y)) (active P u c v l y) := by
  cases y with
  | inl n =>
    simp only [active,Sum.elim_inl,list,nodeColor]
    by_cases hl : live u c v
    · rw [ite_eq_left hl,ite_eq_left hl]
      by_cases hp : onPath (pick P u c l) n
      · rw [ite_eq_left hp]; exact Or.inl rfl
      rw [ite_eq_right hp]
      refine Or.inr ⟨?_,rfl⟩
      intro he
      apply hp
      funext j
      exact (Nat.not_lt_zero _ (he ▸ j.isLt : j.val < 0)).elim
    · rw [ite_eq_right hl,ite_eq_right hl]
  | inr s =>
    simp only [active,Sum.elim_inr,list,forkColor]
    by_cases hl : live u c v
    · rw [ite_eq_left hl,ite_eq_left hl]
      by_cases ha : agrees (pick P u c l) s
      · rw [ite_eq_left ha,ite_eq_left (show bits l (index P u c hh (.inr s)) = s.2.1 from ha)]
        split <;> simp
      · rw [ite_eq_right ha,ite_eq_right (show ¬bits l (index P u c hh (.inr s)) = s.2.1 from ha)]
    · rw [ite_eq_right hl,ite_eq_right hl]

lemma forbidden (y : Site h) (v : Name C B E) (b : Bool) :
    ∃ r, ¬list P u c y v b r := by
  by_cases hl : live u c v
  · cases y with
    | inl n =>
      refine ⟨spare P u c, ?_⟩
      simp only [list,ite_eq_left hl,spare]
      exact fun e => e.elim (P.right _ _) (fun he => P.left _ _ he.2)
    | inr s =>
      by_cases he : b = s.2.1
      · refine ⟨spare P u c,?_⟩
        simp only [list,ite_eq_left hl,ite_eq_left he]
        exact fun e => e.elim (P.right _ _) (P.left _ _)
      · refine ⟨c,?_⟩
        simp only [list,ite_eq_left hl,ite_eq_right he]
        exact (P.right _ _).symm
  · cases y with
    | inl n =>
      exact ⟨idleSub P u v,by simp only [list,ite_eq_right hl]; exact P.left _ _⟩
    | inr s =>
      exact ⟨Name.idle P u v,by simp only [list,ite_eq_right hl]; exact (P.left _ _).symm⟩

/-- In any assignment satisfying the lists and inequalities, the
specified leaf is forced. No assumption is made on the other leaves. -/
theorem force (hh : 0 < h) (l : Address J h) (f : Site h → C)
    (hl : ∀ y, list P u c y u (bits l (index P u c hh y)) (f y))
    (he : ∀ n s, n = prev s ∨ n = next s → f (.inl n) ≠ f (.inr s)) :
    f (.inl (leaf (pick P u c l))) = c := by
  by_cases hc : c = u.1.z
  · have hl' := hl (.inl (leaf (pick P u c l)))
    simpa [list,live,hc,Name.idle] using hl'
  let x := pick P u c l
  have hlive : live u c u := ⟨rfl,hc⟩
  have path : ∀ i : Fin (h+1), f (.inl (atDepth x i)) = c := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have ha := hl (.inl (atDepth x 0))
      simpa only [list,ite_eq_left hlive,atDepth,Fin.val_zero,ne_eq,not_true_eq_false,
        false_and,or_false] using ha
    | succ j ih =>
      let s := route x j
      have hp := he (atDepth x j.castSucc) s (Or.inl rfl)
      have hn := he (atDepth x j.succ) s (Or.inr (route_next x j).symm)
      have hb := hl (.inr s)
      have hb' : bits l (index P u c hh (.inr s)) = s.2.1 := rfl
      simp only [list,ite_eq_left hlive,ite_eq_left hb'] at hb
      have ha := hl (.inl (atDepth x j.succ))
      simp only [list,ite_eq_left hlive] at ha
      rw [ih] at hp
      have hz := hb.resolve_left hp.symm
      exact ha.resolve_right (fun h => hn (h.2.trans hz.symm))
  exact path (Fin.last h)

end Branch
end CriticalSets
