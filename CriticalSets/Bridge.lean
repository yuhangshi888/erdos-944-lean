import CriticalSets.Signals
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

inductive Pos where
  | x | y | z
  deriving DecidableEq
instance : Fintype Pos := ⟨{.x,.y,.z},by intro k; cases k <;> simp⟩
abbrev Place (C : Type) (h : ℕ) := (C × Site h) ⊕ Pos
def head (c : C) (h : ℕ) : Place C h := .inl (c,.inl (root h))

def even : Place C h → Bool
  | .inl (_,.inl _) | .inr .y => true
  | _ => false

def index : Place C h → Node h
  | .inl (_,.inl y) => y
  | .inl (_,.inr s) => Branch.prev s
  | .inr _ => root h

def kind : Place C h → (C × Option Bool) ⊕ Pos
  | .inl (c,.inl _) => .inl (c,none)
  | .inl (c,.inr s) => .inl (c,some s.2.1)
  | .inr k => .inr k

lemma identify {a b : Place C h} (he : kind a = kind b) (hi : index a = index b) :
    a = b := by
  rcases a with ⟨c,(x|⟨i,u,t⟩)⟩|p <;> rcases b with ⟨d,(y|⟨j,v,w⟩)⟩|k <;>
    simp [kind,index,Branch.prev] at he hi ⊢
  all_goals try first | assumption | exact ⟨he,hi⟩
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨rfl,h⟩ := hi
  simp [eq_of_heq h]

variable (P : Palette C J) (T : Target C U) (b : U)
def firstOf : Pos → C
  | .x => T.u
  | .y => T.v
  | .z => T.z
def secondOf : Pos → C
  | .x => T.z
  | .y => T.u
  | .z => T.v

def useJ : Place C h → J
  | .inl (c,_) => axis P T c
  | .inr _ => P.j₀

def allowed (j : Cell r) (y : Place C h) (d : Bool) (z : C) : Prop :=
  match y with
  | .inl (c,.inl t) => nlist T c j t z
  | .inl (c,.inr s) => flist P T c s d z
  | .inr k => z = firstOf T k ∨ z = secondOf T k

def paint (w : Flag U) (j a : Cell r) (l : Address J h) : Place C h → C
  | .inl (c,.inl y) => node P T b c w j a l y
  | .inl (c,.inr s) => sub P T b c w j a l s
  | .inr k =>
    if w = .inl b then if j < a then firstOf T k else secondOf T k
    else if even (C:=C) (h:=h) (.inr k) then idle P T w else off P T w

def edge : Cell r → Place C h → Cell r → Place C h → Prop
  | j,.inl (c,.inl y),k,.inl (d,.inr s) =>
      j = k ∧ c = d ∧ (y = Branch.prev s ∨ y = Branch.next s)
  | j,.inl (c,.inl y),k,.inr .x => ¬T.thin ∧ j = k ∧ c = T.v ∧ y = root h
  | j,.inl (c,.inl y),k,.inr .z => ¬T.thin ∧ k.val+1 = j.val ∧ c = T.u ∧ y = root h
  | j,.inr .y,k,.inr .x | j,.inr .y,k,.inr .z => j = k
  | _,_,_,_ => False

lemma bip {j k : Cell r} {y z : Place C h} (he : edge T j y k z) :
    even y = true ∧ even z = false := by
  unfold edge at he
  split at he <;> first | contradiction | exact ⟨rfl,rfl⟩

lemma on_root (l : Word h) : Branch.onPath l (root h) := funext fun i => Fin.elim0 i

lemma painted (w : Flag U) (a : Cell r) (l : Address J h)
    {j k : Cell r} {y z : Place C h} (he : edge T j y k z) :
    paint P T b w j a l y ≠ paint P T b w k a l z := by
  unfold edge at he
  split at he
  · obtain ⟨rfl,rfl,hh⟩ := he; exact node_sub P T b _ w _ a l _ _ hh
  · obtain ⟨ht,rfl,rfl,rfl⟩ := he
    simp only [paint,node,even,bright,lit,ht,on_root,Ne.symm T.uv,
      false_or,false_implies,true_implies,true_and,and_true,Bool.false_eq_true,ite_false,secondOf,firstOf]
    split_ifs <;> first | exact T.vz | exact T.uv.symm | exact T.uz.symm |
      exact (P.left _ _).symm | (simp only [Fin.le_def,Fin.lt_def] at *; omega)
  · obtain ⟨ht,hk,rfl,rfl⟩ := he
    simp only [paint,node,even,bright,lit,ht,on_root,T.uv,false_or,false_implies,
      true_implies,and_true,Bool.false_eq_true,ite_false,secondOf,firstOf]
    split_ifs <;> first | exact T.uz | exact T.uv | exact T.vz.symm |
      exact (P.left _ _).symm | (simp only [Fin.le_def,Fin.lt_def] at *; omega)
  · subst_vars
    simp only [paint,even,ite_true,Bool.false_eq_true,ite_false,firstOf,secondOf]
    split_ifs <;> first | exact T.uv.symm | exact T.uz | exact (P.left _ _).symm
  · subst_vars
    simp only [paint,even,ite_true,Bool.false_eq_true,ite_false,firstOf,secondOf]
    split_ifs <;> first | exact T.vz | exact T.uv | exact (P.left _ _).symm
  · contradiction

def permit (j : Cell r) (y : Place C h) (w : Flag U) (d : Bool) (z : C) :=
  if w = .inl b then allowed P T j y d z
  else z = if even y then idle P T w else off P T w

lemma ban (j : Cell r) (y : Place C h) (w : Flag U) (d : Bool) :
    ∃ z, ¬permit P T b j y w d z := by
  unfold permit
  by_cases hw : w = .inl b
  · simp only [hw,ite_true]
    rcases y with ⟨c,(x|s)⟩|k
    · exact ⟨P.spare T.z c,fun he => he.elim (P.right _ _) (fun e => P.left _ _ e.1)⟩
    · simp only [allowed,flist]
      by_cases h : c ≠ T.z ∧ d = s.2.1
      · exact ⟨P.spare T.z c,by rw [ite_eq_left h]; exact fun e => e.elim (P.right _ _) (P.left _ _)⟩
      · exact ⟨c,by rw [ite_eq_right h]; exact (P.right _ _).symm⟩
    · exact ⟨P.spare _ _,fun e => e.elim (P.left _ _) (P.right _ _)⟩
  simp only [hw,ite_false]
  exact ⟨_,P.left _ (T.z)⟩

def pad (l : Address J h) (i : Cell h) (j : J) :=
  if hi : i.val < h then l j ⟨i.val,hi⟩ else false

lemma permitted (j a : Cell r) (y : Place C h) (w : Flag U) (l : Address J h)
    (d : Bool) (hd : w = .inl b → d = pad l (index y).1 (useJ P T y)) :
    permit P T b j y w d (paint P T b w j a l y) := by
  by_cases hw : w = .inl b
  · rw [permit,ite_eq_left hw,hd hw,hw]
    rcases y with ⟨c,(x|s)⟩|k
    · exact node_ok _ _ _ _ _ _ _ _
    · have he : pad l (index (.inl (c,.inr s))).1 (useJ P T (.inl (c,.inr s))) =
          l (axis P T c) s.1 := by
        unfold pad
        rw [dite_eq_left (show (index (.inl (c,.inr s))).1.val < h from s.1.isLt)]
        rfl
      rw [he]
      exact sub_ok _ _ _ _ _ _ _ _
    · simp only [allowed,paint,ite_true]; split <;> simp
  rcases y with ⟨c,(x|s)⟩|k <;>
    simp [permit,paint,node,sub,fork,hw,even]

end CriticalSets.Rail
