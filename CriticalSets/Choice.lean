import CriticalSets.Tables
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum

/-! Controls for activation, destination and independent addressing digits.
Tables are kept disjoint and tied by redundant inequality constraints.
A control has an owner, and is constant in each inactive role of its owner. -/

noncomputable section
namespace CriticalSets
open scoped Classical

abbrev Arm := ZMod 4
abbrev Passive := {i : Arm // i ≠ 0}
abbrev Mode (U : Type*) := (U × Bool) ⊕ Passive
abbrev Ctrl (C U D : Type*) := Arm × D × (Mode U → C)

namespace Ctrl
variable {C U D : Type*}

def mode (i a : Arm) (u : U) (b : Bool) : Mode U :=
  if h : i = a then .inl (u,b) else .inr ⟨i-a,sub_ne_zero.mpr h⟩

def ownerAt (i : Arm) : Mode U → Arm
  | .inl _ => i
  | .inr k => i-k.val

lemma mode_owner (i a : Arm) (u : U) (b : Bool) :
    ownerAt i (mode i a u b) = a := by
  unfold mode
  split
  · subst i; rfl
  · simp [ownerAt]

lemma mode_passive {i a : Arm} (h : i ≠ a) (u v : U) (b c : Bool) :
    mode i a u b = mode i a v c := by simp only [mode, dite_eq_right h]

def read (x : Ctrl C U D) (a : Arm) (u : U) (f : D → Bool) : C :=
  x.2.2 (mode x.1 a u (f x.2.1))

lemma read_passive {x : Ctrl C U D} {a : Arm} (h : x.1 ≠ a) (u v : U)
    (f g : D → Bool) : read x a u f = read x a v g :=
  congrArg x.2.2 (mode_passive h _ _ _ _)

/-- First endpoint owns the constraint. Both ends are fixed whenever
this owner is inactive. -/
def diff (x y : Ctrl C U D) : Prop :=
  (∀ a u f, read x a u f ≠ read y a u f) ∧
  ∀ a, x.1 ≠ a → ∀ u v f g, read y a u f = read y a v g

abbrev Wire (C U D : Type*) := {e : Ctrl C U D × Ctrl C U D // diff e.1 e.2}

def endpoint (e : Wire C U D) (b : Bool) : Ctrl C U D := if b then e.val.2 else e.val.1

lemma ends_ne (e : Wire C U D) (a : Arm) (u : U) (f : D → Bool) :
    read (endpoint e false) a u f ≠ read (endpoint e true) a u f := e.property.1 a u f

lemma ends_fixed (e : Wire C U D) (a : Arm) (h : e.val.1.1 ≠ a)
    (u v : U) (f g : D → Bool) (b : Bool) :
    read (endpoint e b) a u f = read (endpoint e b) a v g := by
  cases b
  · exact read_passive (x := e.val.1) h u v f g
  · exact e.property.2 a h u v f g

private lemma certain {i j : Arm} {r s : D} {p q : Mode U → C}
    (h : ∀ a u (f : D → Bool), p (mode i a u (f r)) ≠ q (mode j a u (f s)))
    (h' : i = j ∨ ∀ a u v (b c : Bool), q (mode j a u b) = q (mode j a v c)) :
    diff (i,r,p) (j,s,q) := by
  refine ⟨h,?_⟩
  intro a hne u v f g
  rcases h' with rfl | h'
  · exact congrArg q (mode_passive hne u v _ _)
  · exact h' a u v _ _

variable [Fintype C] [Fintype U] [Nonempty U] [Nonempty D]

/-- The choices recovered from proper control colours, up to a single
permutation of the palette shared by the entire graph. -/
theorem decode (hq : 3 ≤ Fintype.card C) (P : Ctrl C U D → C)
    (hP : ∀ x y, diff x y → P x ≠ P y) :
    ∃ (π : Equiv.Perm C) (a : Arm) (u : U) (bits : D → Bool),
      ∀ x, π (P x) = read x a u bits := by
  obtain ⟨r₀⟩ := ‹Nonempty D›
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let color := fun c : C => P (0,r₀,fun _ => c)
  have inj : Function.Injective color := by
    intro c d e
    by_contra ne
    exact hP (0,r₀,fun _ => c) (0,r₀,fun _ => d) ⟨fun _ _ _ => ne,by intros; rfl⟩ e
  let perm := Equiv.ofBijective color ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  let Q := fun x => perm.symm (P x)
  have norm : ∀ i r c, Q (i,r,fun _ => c) = c := by
    intro i r c
    have hh := perm.apply_symm_apply (P (i,r,fun _ => c))
    change P (0,r₀,fun _ => Q (i,r,fun _ => c)) = P (i,r,fun _ => c) at hh
    by_contra hn
    exact hP (0,r₀,fun _ => Q (i,r,fun _ => c)) (i,r,fun _ => c)
      ⟨fun _ _ _ => hn,by intros; rfl⟩ hh
  have proper : ∀ x y, diff x y → Q x ≠ Q y :=
    fun x y h => perm.symm.injective.ne (hP x y h)
  have dict : ∀ i r, ∃ s, ∀ g, Q (i,r,g) = g s := by
    intro i r
    apply table_rigidity hq _ _ (norm i r)
    exact fun g l h => proper _ _ (certain (fun _ _ _ => h _) (Or.inl rfl))
  choose loc hloc using dict
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  obtain ⟨d,hd,_⟩ := other_two hq c c
  let a := ownerAt 0 (loc 0 r₀)
  have owners : ∀ i r, ownerAt i (loc i r) = a := by
    intro i r
    by_contra hn
    let p := fun s : Mode U => if ownerAt 0 s = a then c else d
    let q := fun s : Mode U => if ownerAt i s = a then d else c
    have he : diff (0,r₀,p) (i,r,q) := by
      apply certain
      · intro j u f
        simp only [p,q,mode_owner]
        split <;> first | exact hd | exact hd.symm
      · right; intros; simp only [q,mode_owner]
    have := proper _ _ he
    rw [hloc,hloc] at this
    exact this ((ite_eq_left (show ownerAt 0 (loc 0 r₀) = a from rfl)).trans (ite_eq_right hn).symm)
  have live : ∀ r, ∃ p, loc a r = .inl p := by
    intro r
    have ho := owners a r
    cases e : loc a r with
    | inl p => exact ⟨p,rfl⟩
    | inr k =>
      rw [e,ownerAt] at ho
      exact (k.property (sub_eq_self.mp ho)).elim
  choose liveAt liveSpec using live
  let u := (liveAt r₀).1
  have agree : ∀ r, (liveAt r).1 = u := by
    intro r
    by_contra hn
    let proj : Mode U → U := Sum.elim Prod.fst (fun _ => u₀)
    let p := fun s => if proj s = u then c else d
    let q := fun s => if proj s = u then d else c
    have he : diff (a,r₀,p) (a,r,q) := by
      apply certain _ (Or.inl rfl)
      intro j v f
      have hp : proj (mode a j v (f r₀)) = proj (mode a j v (f r)) := by
        unfold mode
        split <;> rfl
      simp only [p,q,hp]
      split <;> first | exact hd | exact hd.symm
    have := proper _ _ he
    rw [hloc,hloc,liveSpec,liveSpec] at this
    have hn' : proj (.inl (liveAt r)) ≠ u := hn
    have he' : proj (.inl (liveAt r₀)) = u := rfl
    exact this ((ite_eq_left he').trans (ite_eq_right hn').symm)
  refine ⟨perm.symm,a,u,fun r => (liveAt r).2,?_⟩
  rintro ⟨i,r,g⟩
  change Q (i,r,g) = g (mode i a u (liveAt r).2)
  rw [hloc]
  congr 1
  unfold mode
  split
  · subst i
    rw [liveSpec]
    exact congrArg Sum.inl (Prod.ext (agree r) rfl)
  · rename_i h
    have ho := owners i r
    cases e : loc i r with
    | inl p => rw [e,ownerAt] at ho; exact (h ho).elim
    | inr k =>
      rw [e,ownerAt] at ho
      apply congrArg Sum.inr
      exact Subtype.ext (by simp [← ho])

end Ctrl
end CriticalSets
