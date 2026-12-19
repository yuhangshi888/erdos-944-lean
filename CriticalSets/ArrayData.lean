import CriticalSets.Link
import CriticalSets.Choice
import Mathlib.Tactic.DeriveFintype

/-! Finite palette data, array types and the form of an output. -/
noncomputable section
namespace CriticalSets
open scoped Classical

variable {C B J : Type} {E h : ℕ}

structure Palette (C J : Type) where
  j₀ : J
  axis : C → C → J
  covers : ∀ z j, ∃ c, c ≠ z ∧ axis z c = j
  spare : C → C → C
  left : ∀ a b, spare a b ≠ a
  right : ∀ a b, spare a b ≠ b

namespace Palette

def make [Fintype C] [Fintype J] (hj : 2 ≤ Fintype.card J)
    (hc : Fintype.card C = Fintype.card J + 1) : Palette C J := by
  let j₀ := Classical.choice (Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega))
  let e : Option J ≃ C := Fintype.equivOfCardEq (by rw [Fintype.card_option,hc])
  let p := fun z : C => e.trans (Equiv.swap (e none) z)
  have p₀ : ∀ z, p z none = z := by intro z; simp [p]
  let axis := fun z c => ((p z).symm c).getD j₀
  have h : ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b := other_two (by omega)
  refine ⟨j₀,axis,?_,fun a b => (h a b).choose,
    fun a b => (h a b).choose_spec.1,fun a b => (h a b).choose_spec.2⟩
  intro z j
  refine ⟨p z (some j),?_,?_⟩
  · exact fun he => Option.some_ne_none _ ((p z).injective (he.trans (p₀ z).symm))
  · simp [axis]

def twin (x y : C) (h : x ≠ y) : Bool ↪ C :=
  ⟨fun b => if b then y else x, by
    intro a b he
    cases a <;> cases b <;> first | rfl | exact (h he).elim | exact (h he.symm).elim⟩

def away (P : Palette C J) (v : Bool ↪ C) : C := P.spare (v false) (v true)

lemma away_ne (P : Palette C J) (v : Bool ↪ C) (b : Bool) : P.away v ≠ v b := by
  cases b
  · exact P.left _ _
  · exact P.right _ _

lemma avoid (v : Bool ↪ C) (c : C) : ∃ b, v b ≠ c := by
  by_contra! he
  exact Bool.false_ne_true (v.injective ((he false).trans (he true).symm))

end Palette

/-- A type lists an instruction, a profile for every possible instruction,
the base colour and the parameters for the two intervening roles. -/
structure Tag (C B : Type) where
  plan : Option B
  t : Option B → C
  z : C
  i : C
  p : C
  pair : Bool ↪ C
  good : t plan ≠ z

instance [Fintype C] [Fintype B] : Fintype (Tag C B) := by
  let f := fun t : Tag C B => (t.plan,t.t,t.z,t.i,t.p,t.pair)
  apply Fintype.ofInjective f
  rintro ⟨a,b,c,d,e,u,h⟩ ⟨a',b',c',d',e',u',h'⟩ he
  simp [f] at he
  rcases he with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

def Tag.basic (P : Palette C J) (t : Option B → C) (i p : C) : Tag C B :=
  ⟨none,t,P.spare (t none) (t none),i,P.spare p p,
    Palette.twin p (P.spare p p) (P.left _ _).symm,(P.left _ _).symm⟩

abbrev Name (C B : Type) (E : ℕ) := Tag C B × (Bool ⊕ Fin E)

abbrev Word (h : ℕ) := Fin h → Bool
abbrev Address (J : Type) (h : ℕ) := J → Word h
abbrev Digit (J : Type) (h : ℕ) := J × Fin h

def bits (l : Address J h) : Digit J h → Bool := fun e => l e.1 e.2

namespace Name
def line (t : Tag C B) : Name C B E := (t, .inl false)
def grid (t : Tag C B) : Name C B E := (t, .inl true)
def extra (t : Tag C B) (e : Fin E) : Name C B E := (t, .inr e)

def narrow (u : Name C B E) : Prop := u.2 = .inl false
@[simp] lemma line_narrow (t : Tag C B) : narrow (line (E := E) t) := rfl
@[simp] lemma grid_wide (t : Tag C B) : ¬narrow (grid (E := E) t) := by simp [narrow,grid]
@[simp] lemma extra_wide (t : Tag C B) (e : Fin E) : ¬narrow (extra t e) :=
  by simp [narrow,extra]

variable (P : Palette C J)

def axis (u : Name C B E) (c : C) : J :=
  if narrow u then P.j₀ else P.axis u.1.z c

lemma covers (u : Name C B E) (hu : ¬narrow u) (j : J) :
    ∃ c, c ≠ u.1.z ∧ axis P u c = j := by
  simpa [axis,hu] using P.covers u.1.z j

/-- The fallback on nonchosen arrays also anticipates the change to
the profile prescribed by the chosen array. -/
def idle (u v : Name C B E) : C :=
  if u = v then u.1.z else P.spare (u.1.t v.1.plan) (u.1.t v.1.plan)

def out (u : Name C B E) (c : C) (v : Name C B E)
    (l : Address J h) (x : Word h) : C :=
  if u = v ∧ x = l (axis P u c) then c else idle P u v

@[simp] lemma out_hit (u : Name C B E) (c : C) (l : Address J h) :
    out P u c u l (l (axis P u c)) = c := by simp [out]

lemma out_miss (u v : Name C B E) (hne : u ≠ v) (c : C)
    (l : Address J h) (x : Word h) : out P u c v l x ≠ u.1.t v.1.plan := by
  simp only [out,idle,hne,false_and,ite_false]
  exact P.left _ _

lemma out_zero (u : Name C B E) (c : C) (l : Address J h) (x : Word h)
    (hmiss : x ≠ l (axis P u c)) : out P u c u l x = u.1.z := by
  simp [out,hmiss,idle]

end Name
end CriticalSets
