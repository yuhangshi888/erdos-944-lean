import CriticalSets.Plate
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}
open Regular
variable {A : I C B n → Type} {S G E F : Type} [Fintype J] [Fintype C]
  {P : CriticalSets.Palette C J} {D : Plan C B}
  {M : Floor A J h r}
  {H : Circuit C (Label C B) B J S G E F n h R r}

abbrev Id (S G : Type) (s : ℕ) := S ⊕ G × Fin (2*s)
abbrev Batch (C E F : Type) [Fintype C] (h : ℕ) :=
  Option ((E ⊕ F) × Cell (bucket C h))

def indexOf (H : Circuit C (Label C B) B J S G E F n h R r) :
    Id S G s → I C B n
  | .inl x => homeS (H.sc x) (H.si x) (H.st x)
  | .inr (g,_) => homeG (H.gc g) (H.gi g) (H.gt g)
def batchOf (H : Circuit C (Label C B) B J S G E F n h R r) :
    Id S G s → Batch C E F h
  | .inl x => some (.inl (H.sKey x).1,(H.sKey x).2)
  | .inr (g,_) => some (.inr (H.gKey g).1,(H.gKey g).2)

structure MapTo (M : Floor A J h r) (H : Circuit C (Label C B) B J S G E F n h R r) (s : ℕ)
    where
  put : Id S G s ↪ Room A J h r
  place : ∀ x, (put x).1 = indexOf H x
  isCore : ∀ x, (loc (put x)).2.2.2 = none
  slices : ∀ g k a b j x, M.layer (put (.inr (g,a))) = M.layer (put (.inr (k,b))) →
    M.hit (put (.inr (g,a))) j x → M.hit (put (.inr (k,b))) j x → H.gKey g = H.gKey k

namespace MapTo
variable (Q : MapTo M H s)

abbrev one (x : S) := Q.put (.inl x)
abbrev many (g : G) (a : Fin (2*s)) := Q.put (.inr (g,a))

lemma where_at (x : Id S G s) : loc (Q.put x) =
    ((indexOf H x).1,(indexOf H x).2.1,main (indexOf H x).2.2) := by
  apply Prod.ext
  · exact congrArg (fun i : I C B n => i.1) (Q.place x)
  apply Prod.ext
  · exact congrArg (fun i => i.2.1) (Q.place x)
  exact Prod.ext (congrArg (fun i => i.2.2) (Q.place x)) (Q.isCore x)

lemma loc_s (x) : loc (Q.one x) = (H.sc x,H.si x,main (H.st x,none)) := Q.where_at _
lemma loc_g (g a) : loc (Q.many g a) = (H.gc g,H.gi g,main (H.gt g,some false)) := Q.where_at _
lemma core_ne (x : Id S G s) (i j y) : Q.put x ≠ pool i j y := by
  intro h
  have := Q.isCore x
  rw [h] at this
  contradiction

def key : Room A J h r → Batch C E F h :=
  Function.extend Q.put (batchOf H) (fun _ => none)
def classOf (i : I C B n) (x : A i) := Q.key (core i x)
lemma key_put (x) : Q.key (Q.put x) = batchOf H x := Q.put.injective.extend_apply _ _ _
lemma key_empty {v : Room A J h r} (hv : ¬∃ x, Q.put x = v) : Q.key v = none :=
  Function.extend_apply' _ _ _ hv

lemma sliceKey {x y : Room A J h r} (he : loc x = loc y) (hl : M.layer x = M.layer y)
    {j : J} {v : Word h} (hx : M.hit x j v) (hy : M.hit y j v)
    (hp : ∃ a, Q.put a = x) (hq : ∃ b, Q.put b = y) : Q.key x = Q.key y := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨t,rfl⟩ := hq
  rcases u with x|⟨g,a⟩ <;> rcases t with y|⟨k,b⟩
  · have ht : inLine (loc (Q.one x)).2.2 := by rw [Q.loc_s]; exact ⟨rfl,rfl⟩
    have hi := congrArg (fun p => (p.1,p.2.1,p.2.2.1)) he
    have hc : (Q.one x).1 = (Q.one y).1 := hi
    have hxy : ∀ (z w : Room A J h r), z.1 = w.1 → loc z = loc w → inLine (loc z).2.2 →
        M.hit z j v → M.hit w j v → z = w := by
      rintro ⟨i,z|z⟩ ⟨l,w|w⟩ hi e h u t <;> cases hi <;> simp [inLine,loc] at h e
      exact congrArg (core i) ((M.tiles i).unique h _ _ _ _ u t)
    exact congrArg Q.key (hxy _ _ hc he ht hx hy)
  · rw [Q.where_at,Q.where_at] at he; simp [indexOf,homeS,homeG,main] at he
  · rw [Q.where_at,Q.where_at] at he; simp [indexOf,homeS,homeG,main] at he
  rw [Q.key_put,Q.key_put,batchOf,batchOf,Q.slices g k a b j v hl hx hy]

variable (P : CriticalSets.Palette C J) (D : Plan C B)
def blank (w : Row C (Label C B) J n h r) (t : SiteId C B n) :=
  let u := D.target t.2.2
  if w.role t.2.1 = 1 then u.t (w.atCell t.1) else if w.role t.2.1 = 2 then u.i
  else if w.role t.2.1 = 3 then P.spare u.p u.p else P.away u.pair

def raw (w : Row C (Label C B) J n h r) : Room A J h r → C :=
  Function.extend Q.put (Sum.elim (H.single w) (fun p => H.group w p.1))
    (fun x => blank P D w (loc x))

lemma raw_s (w x) : Q.raw P D w (Q.one x) = H.single w x :=
  Q.put.injective.extend_apply _ _ _
lemma raw_g (w g a) : Q.raw P D w (Q.many g a) = H.group w g :=
  Q.put.injective.extend_apply _ _ _
lemma raw_empty (w) {v} (hv : ¬∃ x, Q.put x = v) :
    Q.raw P D w v = blank P D w (loc v) := Function.extend_apply' _ _ _ hv

variable (hH : H.Sound D.toChart P)
include hH

lemma raw_role (w : Row C (Label C B) J n h r) (v : Room A J h r) :
    (w.role (loc v).2.1 = 1 → Q.raw P D w v = (D.target (loc v).2.2).t (w.atCell (loc v).1)) ∧
    (w.role (loc v).2.1 = 2 → Q.raw P D w v = (D.target (loc v).2.2).i) ∧
    (w.role (loc v).2.1 = 3 → Q.raw P D w v ≠ (D.target (loc v).2.2).p) := by
  by_cases hv : ∃ x, Q.put x = v
  · obtain ⟨x|⟨g,a⟩,rfl⟩ := hv
    · simp only [show Q.put (.inl x) = Q.one x from rfl,Q.loc_s,Q.raw_s,
        ← D.ls,D.lineT,D.lineI,D.lineP,Function.comp_apply]
      exact hH.sFollows w x
    simp only [show Q.put (.inr (g,a)) = Q.many g a from rfl,Q.loc_g,Q.raw_g,
      ← D.gs,D.gridT,D.gridI,D.gridP,Function.comp_apply]
    exact hH.gFollows w g
  rw [Q.raw_empty P D w hv]
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · simp [blank,e]
  · simp [blank,e,show (2:Arm) ≠ 1 by decide]
  · simp only [blank,e,ite_eq_right (show (3:Arm) ≠ 1 by decide),
      ite_eq_right (show (3:Arm) ≠ 2 by decide),ite_true]
    exact P.left _ _

lemma raw_fixed (w : Row C (Label C B) J n h r) p (x : Room A J h r)
    (ha : w.role (loc x).2.1 = 0) : Q.raw P D (w.alter p) x = Q.raw P D w x := by
  by_cases hv : ∃ a, Q.put a = x
  · obtain ⟨a|⟨g,t⟩,rfl⟩ := hv
    · exact (Q.raw_s _ _ _ a).trans ((hH.sFixed w p a).trans (Q.raw_s _ _ _ a).symm)
    have e : w.role (H.gi g) = 0 := by rw [← show (loc (Q.many g t)).2.1 = H.gi g
      from congrArg (fun p => p.2.1) (Q.loc_g g t)]; exact ha
    exact (Q.raw_g _ _ _ g t).trans ((hH.gFixed w p g e).trans (Q.raw_g _ _ _ g t).symm)
  rw [Q.raw_empty P D _ hv,Q.raw_empty P D _ hv]; rfl
end MapTo
end CriticalSets.Rail
