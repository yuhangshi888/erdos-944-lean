import CriticalSets.Wires
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

variable [Fintype C] (P : Palette C J) (T : Target C U) (b : U)

def forkPair (c : C) :=
  if card C = 3 then Palette.twin (P.spare T.z c) c (P.right _ _)
  else mask P (fresh c T.z (P.spare T.z c))
def pairFor : (C × Option Bool) ⊕ Pos → Bool ↪ C
  | .inl (c,none) => omit2 P c T.z
  | .inl (c,some _) => forkPair P T c
  | .inr k => omit2 P (firstOf T k) (secondOf T k)

lemma avoid_paint (hq : 3 ≤ card C) (w : Flag U) (a : Cell r) (l : Address J h) (y : Place C h) :
    ∃ d, ∀ (z : Place C h) (j : Cell r), kind y = kind z →
      rank (id : C → C) (index y).1 = rank (id : C → C) (index z).1 →
      paint P T b w j a l z ≠ pairFor P T (kind z) d := by
  by_cases hw : w = .inl b
  swap
  · obtain ⟨d,hd⟩ := Palette.avoid (pairFor P T (kind y))
      (if even y then idle P T w else off P T w)
    refine ⟨d,fun z j he _ => ?_⟩
    rw [← he]
    have h : even y = even z := by
      rcases y with ⟨c,(p|s)⟩|k <;> rcases z with ⟨e,(t|f)⟩|o <;> simp [kind,even] at he ⊢
      rw [he]
    rw [h] at hd
    rcases z with ⟨c,(p|s)⟩|k <;>
      simpa only [paint,node,sub,fork,hw,false_and,ite_true,ite_false,Bool.false_eq_true,even] using hd.symm
  subst w
  rcases y with ⟨c,(p|s)⟩|k
  · refine ⟨false,?_⟩
    rintro (⟨e,(x|t)⟩|o) j he _ <;> simp [kind] at he
    simp only [paint,node,ite_true,kind,pairFor]
    split
    · exact omit2_left P _ _
    · exact omit2_right P _ _
  · let m := c ≠ T.z ∧ Branch.agrees (l (axis P T c)) s
    refine ⟨if card C = 3 ∧ ¬m then true else false,?_⟩
    rintro (⟨e,(x|t)⟩|o) j he hr <;> simp [kind] at he
    obtain ⟨rfl,he⟩ := he
    simp only [paint,sub,fork,true_and,ite_true,kind,pairFor,forkPair]
    by_cases hc : card C = 3
    · rw [ite_eq_left hc]
      have hv := congrArg Fin.val hr
      simp only [rank,hc,ite_true,index,Branch.prev,Fin.val_castSucc] at hv
      have hm : m ↔ c ≠ T.z ∧ Branch.agrees (l (axis P T c)) t := by
        unfold m Branch.agrees
        rw [he,show s.1 = t.1 from Fin.ext hv]
      by_cases hn : m
      · rw [ite_eq_right (fun h : card C = 3 ∧ ¬m => h.2 hn),ite_eq_right (hm.mp hn).1,ite_eq_left (hm.mp hn).2]
        change (if _ then _ else _) ≠ P.spare T.z c
        split
        · exact (P.left _ _).symm
        · exact (P.right _ _).symm
      · rw [ite_eq_left (And.intro hc hn)]
        change (if _ then _ else _) ≠ c
        split_ifs <;> first | exact P.right _ _ | exact (hn (hm.mpr ⟨by assumption,by assumption⟩)).elim
    rw [ite_eq_right hc,ite_eq_right (fun h : card C = 3 ∧ ¬m => hc h.1)]
    obtain ⟨h₁,h₂,h₃⟩ := fresh_ok (by omega) c T.z (P.spare T.z c)
    change (if _ then _ else _) ≠ fresh c T.z (P.spare T.z c)
    split_ifs <;> first | exact h₁.symm | exact h₂.symm | exact h₃.symm
  · refine ⟨false,?_⟩
    rintro (⟨e,(x|t)⟩|o) j he _ <;> simp [kind] at he
    simp only [paint,ite_true,kind,pairFor]
    split
    · exact omit2_left P _ _
    · exact omit2_right P _ _

def treeTag (y : Place C h) : Tag C B :=
  if even y then
    ⟨none,fun _ => P.spare T.i T.i,T.i,T.p,P.away T.pair,pairFor P T (kind y),P.left _ _⟩
  else
    ⟨none,fun _ => T.i,P.spare T.i T.i,P.spare T.p T.p,T.pair false,pairFor P T (kind y),
      (P.left _ _).symm⟩

def earlier (w : Row C U J n h r) (c : Cell n) (i : Arm) (j : Cell r) : Place C h → C
  | .inl (z,.inl y) => T.pair (if y.1.val = h then w.pick (c,i,b,j,z,Branch.pad y) else false)
  | .inr .y => T.pair false
  | _ => P.away T.pair

def tree (D : Chart C U B) (w : Row C U J n h r) (c : Cell n) (i : Arm) (j : Cell r)
    (y : Place C h) : C :=
  if w.role i = 0 then paint P T b (w.atCell c) j w.layer w.l y
  else if w.role i = 1 then (treeTag P T y).t (D.plan (w.atCell c))
  else if w.role i = 2 then (treeTag (B:=B) P T y).i
  else earlier P T b w c i j y

variable (D : Chart C U B) (w : Row C U J n h r) (c : Cell n) (i : Arm) (j : Cell r)
lemma tree_before (hp : w.role i = 3) (y : Place C h) :
    tree P T b D w c i j y = earlier P T b w c i j y := by
  rw [tree,hp,ite_eq_right (show (3:Arm) ≠ 0 by decide),
    ite_eq_right (show (3:Arm) ≠ 1 by decide),ite_eq_right (show (3:Arm) ≠ 2 by decide)]

lemma obey_tree (y : Place C h) :
    w.follows D c i (treeTag P T y) (tree P T b D w c i j y) := by
  refine ⟨fun ht => ?_,fun hi => ?_,fun hp => ?_⟩
  · rw [tree,ht,ite_eq_right (show (1:Arm) ≠ 0 by decide),ite_eq_left rfl]
  · rw [tree,hi,ite_eq_right (show (2:Arm) ≠ 0 by decide),
      ite_eq_right (show (2:Arm) ≠ 1 by decide),ite_eq_left rfl]
  rw [tree_before _ _ _ _ _ _ _ _ hp]
  rcases y with ⟨z,(x|s)⟩|(_|_|_) <;>
    simp only [treeTag,earlier,even,Bool.false_eq_true,ite_false,ite_true] <;>
    first | exact P.away_ne _ _ | exact (P.away_ne _ _).symm

lemma paired {k : Cell r} {y z : Place C h} (he : edge T j y k z) :
    tree P T b D w c i j y ≠ tree P T b D w c i k z ∧
    (w.role i = 1 → tree P T b D w c i k z = (treeTag (B:=B) P T y).z ∧
      tree P T b D w c i j y = (treeTag (B:=B) P T z).z) := by
  obtain ⟨hy,hz⟩ := bip T he
  have h₁ := obey_tree P T b D w c i j y
  have h₂ := obey_tree P T b D w c i k z
  refine ⟨?_,fun ht => ?_⟩
  · rcases arms (w.role i) with ha|ht|hi|hp
    · rw [tree,tree,ite_eq_left ha,ite_eq_left ha]
      exact painted P T b _ _ _ he
    · rw [h₁.1 ht,h₂.1 ht,treeTag,treeTag,hy,hz,ite_eq_left rfl,ite_eq_right Bool.false_ne_true]
      exact P.left _ _
    · rw [h₁.2.1 hi,h₂.2.1 hi,treeTag,treeTag,hy,hz,ite_eq_left rfl,ite_eq_right Bool.false_ne_true]
      exact (P.left _ _).symm
    · rw [tree_before _ _ _ _ _ _ _ _ hp,tree_before _ _ _ _ _ _ _ _ hp]
      have hh : earlier P T b w c i k z = P.away T.pair := by
        rcases z with ⟨d,(t|s)⟩|(_|_|_) <;> first | rfl | contradiction
      rw [hh]
      rcases y with ⟨d,(t|s)⟩|(_|_|_) <;> first | exact (P.away_ne _ _).symm | contradiction
  rw [h₁.1 ht,h₂.1 ht,treeTag,treeTag,hy,hz,ite_eq_left rfl,ite_eq_right Bool.false_ne_true]
  exact ⟨rfl,rfl⟩

end CriticalSets.Rail
