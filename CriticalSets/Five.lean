import CriticalSets.Ceiling
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

open Regular
namespace Five
def col (a b : Fin 5) : Fin 3 :=
  if a = 0 then (if b = 0 ∨ b = 2 then 1 else if b = 3 then 2 else 0)
  else if a = 1 ∨ a = 2 then (if b = 0 ∨ b = 2 then 1 else if b = 4 then 2 else 0)
  else if a = 3 then (if b = 0 then 1 else if b = 2 ∨ b = 4 then 2 else 0)
  else if b = 0 ∨ b = 3 then 1 else if b = 2 then 2 else 0

def act (i : Fin 5) (b : Bool) : Fin 3 :=
  if i = 0 then if b then 1 else 0 else if i = 1 ∨ i = 4 then 2 else if i = 2 then 0 else 1

lemma proper (i a b) (h : Next a b) : col i a ≠ col i b :=
  (by decide : ∀ i a b : Fin 5, a+1=b ∨ b+1=a → col i a ≠ col i b) i a b h
lemma common (a b) (h : Next a b) : col a b = col a (a+1) :=
  (by decide : ∀ a b : Fin 5, a+1=b ∨ b+1=a → col a b = col a (a+1)) a b h
lemma properA (a b x y) (h : Next a b) : act a x ≠ act b y :=
  (by decide : ∀ a b : Fin 5, ∀ x y, a+1=b ∨ b+1=a → act a x ≠ act b y) a b x y h
lemma col0 (a) : col a 0 = 1 := (by decide : ∀ a, col a 0 = 1) a

variable (P : CriticalSets.Palette C J)
def tri (a b : C) (x : Fin 3) := if x = 0 then a else if x = 1 then b else P.spare a b
lemma tri_inj {a b : C} (h : a ≠ b) : Function.Injective (tri P a b) := by
  intro i j e
  fin_cases i <;> fin_cases j <;>
    simp [tri,h,Ne.symm h,P.left,P.right,Ne.symm (P.left a b),Ne.symm (P.right a b)] at e ⊢

def select : Flag (Label C B) → Option B
  | .inl (t,none) => t.1.plan
  | _ => none
def pos : Flag (Label C B) → Fin 5
  | .inl (_,some (j,_)) => j
  | _ => 0

def firstHue (t : Base C B) (f : Flag (Label C B)) :=
  if f = .inl (main t) then t.1.z else P.spare (t.1.t (select f)) (t.1.t (select f))

lemma diff (t : Base C B) (f : Flag (Label C B)) : t.1.t (select f) ≠ firstHue P t f := by
  rw [firstHue]; split
  · subst f; exact t.1.good
  exact (P.left _ _).symm

def ring (t : Base C B) (f : Flag (Label C B)) (j : Fin 5) :=
  tri P (t.1.t (select f)) (firstHue P t f) (col (pos f) j)
lemma zero (t : Base C B) (f) : ring P t f 0 = firstHue P t f := by simp [ring,col0,tri]

def std (a : C) (j : Fin 5) := tri P a (P.spare a a) (col 0 j)
lemma std_neq (z : C) {a b} (h : Next a b) : std P z a ≠ std P z b :=
  (tri_inj P (P.left _ _).symm).ne (proper 0 _ _ h)
def past (t : Base C B) (j : Fin 5) :=
  tri P (P.spare t.1.p t.1.p) t.1.p (col 0 j)

def live (t : Base C B) (j : Fin 5) (b : Bool) :=
  tri P (t.1.pair false) (t.1.pair true) (act j b)

def target (u : Label C B) : Target C (Label C B) :=
  let t := u.1
  let z := match u.2 with
    | none => t.1.z
    | some (j,_) => ring P t (.inl (pond t j 0)) (j+1)
  let i := u.2.elim t.1.i (fun p => std P t.1.i p.1)
  let p := u.2.elim t.1.p (fun k => P.spare (past P t k.1) (past P t k.1))
  let pair := u.2.elim t.1.pair (fun k => omit2 P (live P t k.1 false) (live P t k.1 true))
  let f := u.2.elim (t.1.t ∘ select) (fun k f => ring P t f k.1)
  let a := P.spare z z
  ⟨z,i,p,pair,f,inLine u,a,P.spare z a,(P.right _ _).symm,P.left _ _,P.left _ _⟩

lemma same_ring (t : Base C B) (a b : Fin 5) (d : Fin 4) :
    ring P t (.inl (pond t a d)) b =
    tri P (t.1.t none) (P.spare (t.1.t none) (t.1.t none)) (col a b) := by
  rw [ring,firstHue,ite_eq_right (by simp [main,pond])]; rfl

def build : Plan C B where
  target := target P
  plan := select
  line t := main (t,none)
  grid t := main (t,some false)
  lineThin _ := ⟨rfl,rfl⟩
  gridWide _ h := by cases h.1
  lineT _ := rfl
  gridT _ := rfl
  lineI _ := rfl
  gridI _ := rfl
  lineP _ := rfl
  gridP _ := rfl
  linePair _ := rfl
  gridPair _ := rfl
  gridZ _ := rfl
  gridPlan _ := rfl
  good := by
    rintro ⟨t,_|⟨j,d⟩⟩
    · exact t.1.good
    change ring P t (.inl (pond t j d)) j ≠ ring P t (.inl (pond t j 0)) (j+1)
    rw [same_ring,same_ring]
    exact (tri_inj P (P.left _ _).symm).ne (proper j _ _ (.inl rfl))
  ls _ := rfl
  gs _ := rfl
  thin _ := Iff.rfl
  cycle t _ _ _ _ f h := (tri_inj P (diff P t f)).ne (proper (pos f) _ _ h)
  between t d f := by
    change t.1.t (select f) ≠ ring P t f 0
    rw [zero]; exact diff _ _ _
  cycleI t _ _ _ _ h := std_neq P t.1.i h
  betweenI t d := (P.left _ _).symm
  free t a b d e h := by
    change ring P t (.inl (pond t a d)) b = ring P t (.inl (pond t a 0)) (a+1)
    rw [same_ring,same_ring,common _ _ h]
  zMain t d := by
    change ring P t (.inl (main t)) 0 = t.1.z
    rw [zero,firstHue,ite_eq_left rfl]
  zPond t d := by
    change t.1.t none = ring P t (.inl (pond t 0 0)) (0+1)
    rw [same_ring]; rfl
  active := live P
  active0 t b := by cases b <;> rfl
  activeProper t a b x y h := (tri_inj P (t.1.pair.injective.ne Bool.false_ne_true)).ne
    (properA a b x y h)
  avoid t a d x := by
    cases x
    · exact omit2_left P _ _
    exact omit2_right P _ _
  pre := past P
  pre0 t := rfl
  preProper t a b h := (tri_inj P (P.left _ _)).ne (proper 0 _ _ h)
  preAvoid t a d := (P.left _ _).symm
end Five
end CriticalSets.Rail
