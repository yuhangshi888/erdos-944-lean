import CriticalSets.Design

/-! From abstract groups to physical vertices.  Several points of a grid
can be identified with a single vertex if they form a box.  Thus an
output of address x can have more than one neighbour in a slice. -/

noncomputable section
namespace CriticalSets
open scoped Classical
variable {C B J S G V : Type} {E h m : ℕ}

/-- The line arrays use just the distinguished coordinate. A box in
a wide array can be separated from each other box by some coordinate. -/
structure Slots (P : Palette C J) (B : Type) (E h : ℕ) (V : Type) where
  loc : V → Arm × Name C B E
  home : V → Address J h
  hit : V → J → Word h → Prop
  inside : ∀ v j, hit v j (home v j)
  full : ∀ a u (l : Address J h), ∃ v, loc v = (a,u) ∧
    ∀ c, hit v (Name.axis P u c) (l (Name.axis P u c))
  line : ∀ {v y}, loc v = loc y → Name.narrow (loc v).2 →
    ∀ x, hit v P.j₀ x → hit y P.j₀ x → v = y
  apart : ∀ {v y}, loc v = loc y → ¬Name.narrow (loc v).2 → v ≠ y →
    ∃ j, ¬hit y j (home v j)

abbrev UnitsOf (S G : Type) (m : ℕ) := S ⊕ (G × Fin m)

structure Placement (P : Palette C J) (D : Design C B J E h S G) (V : Type) (m : ℕ)
    extends Slots P B E h V where
  put : UnitsOf S G m ↪ V
  asingle : ∀ s, loc (put (.inl s)) = (D.so s, Name.line (D.st s))
  agroup : ∀ g t, loc (put (.inr (g,t))) = (D.go g, Name.grid (D.gt g))
  slice : ∀ g t g' t' j x, hit (put (.inr (g,t))) j x →
    hit (put (.inr (g',t'))) j x → D.same g g'

namespace Placement
variable {P : Palette C J} {D : Design C B J E h S G}
variable (R : Placement P D V m) (H : D.Valid P)
variable (w : Setting C B J E h)

/-- The spare vertices which merely fill out an array also have to
satisfy the role conditions. In the active role avoid the whole pair. -/
def filler (p : Arm × Name C B E) : C :=
  let r := w.role p.1
  let z := p.2.1
  if r = 1 then z.t w.u.1.plan
  else if r = 2 then z.i
  else if r = 3 then P.spare z.p z.p
  else P.away z.pair

def base : V → C :=
  Function.extend R.put (Sum.elim (D.sc w) (fun p => D.gc w p.1))
    (fun y => filler (P := P) w (R.loc y))

lemma baseS (s : S) : R.base w (R.put (.inl s)) = D.sc w s :=
  R.put.injective.extend_apply _ _ _

lemma baseG (g : G) (t : Fin m) : R.base w (R.put (.inr (g,t))) = D.gc w g :=
  R.put.injective.extend_apply _ _ _

lemma baseF (v : V) (hn : ¬∃ p, R.put p = v) :
    R.base w v = filler (P := P) w (R.loc v) :=
  Function.extend_apply' _ _ _ hn

include H

lemma follows (v : V) :
    w.follows (R.loc v).1 (R.loc v).2.1 (R.base w v) := by
  by_cases hv : ∃ p, R.put p = v
  · obtain ⟨s|⟨g,t⟩,rfl⟩ := hv
    · rw [R.asingle,R.baseS]
      exact H.singles w s
    · rw [R.agroup,R.baseG]
      exact H.groups w g
  · rw [R.baseF w v hv]
    refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩
    · simp [filler,he]
    · simp [filler,he,show (2 : Arm) ≠ 1 by decide]
    · simp only [filler,he,show (3 : Arm) ≠ 1 by decide,
        show (3 : Arm) ≠ 2 by decide,ite_false,ite_true]
      exact P.left _ _

lemma invariant (r : Picks C B E h) (v : V) (ha : (R.loc v).1 = w.a) :
    R.base (w.repick r) v = R.base w v := by
  by_cases hv : ∃ p, R.put p = v
  · obtain ⟨s|⟨g,t⟩,rfl⟩ := hv
    · rw [R.baseS,R.baseS,H.fixedS]
    · rw [R.agroup] at ha
      rw [R.baseG,R.baseG,H.fixedG w _ g (w.role_zero.mpr ha)]
  · rw [R.baseF _ _ hv,R.baseF _ _ hv]; rfl

/-- One choice works uniformly on each entire slice. -/
lemma one (u : Name C B E) (c : C) (x : Word h) :
    ∃ b, ∀ v, R.loc v = (w.a,u) → R.hit v (Name.axis P u c) x →
      R.base w v ≠ u.1.pair b := by
  let j := Name.axis P u c
  by_cases hn : Name.narrow u
  · have hj : j = P.j₀ := ite_eq_left hn
    by_cases hv : ∃ v, R.loc v = (w.a,u) ∧ R.hit v P.j₀ x
    · obtain ⟨v,hv,hx⟩ := hv
      obtain ⟨b,hb⟩ := Palette.avoid u.1.pair (R.base w v)
      refine ⟨b,fun y hy h => ?_⟩
      have he := R.line (hy.trans hv.symm) (by rw [hy]; exact hn) x
        (hj ▸ (show R.hit y j x from h)) hx
      rw [he]; exact hb.symm
    · refine ⟨false,fun y hy h => ?_⟩
      exact (hv ⟨y,hy,hj ▸ (show R.hit y j x from h)⟩).elim
  have noLine : ∀ s, R.loc (R.put (.inl s)) ≠ (w.a,u) := by
    intro s he
    rw [R.asingle] at he
    exact hn ((Prod.mk.inj he).2 ▸ Name.line_narrow _)
  have hF : ∀ v, R.loc v = (w.a,u) → (¬∃ p, R.put p = v) →
      ∀ b, R.base w v ≠ u.1.pair b := by
    intro v hv hf b
    rw [R.baseF _ _ hf,hv]
    simp only [filler,w.role_self,show (0 : Arm) ≠ 1 by decide,
      show (0 : Arm) ≠ 2 by decide,show (0 : Arm) ≠ 3 by decide,ite_false]
    exact P.away_ne _ _
  by_cases hg : ∃ g t, R.loc (R.put (.inr (g,t))) = (w.a,u) ∧ R.hit (R.put (.inr (g,t))) j x
  · obtain ⟨g,t,hg,hx⟩ := hg
    rw [R.agroup] at hg
    obtain ⟨b,hb⟩ := H.avoids w g (w.role_zero.mpr (Prod.mk.inj hg).1)
    refine ⟨b,fun v hv hh => ?_⟩
    by_cases he : ∃ p, R.put p = v
    · obtain ⟨s|⟨k,r⟩,rfl⟩ := he
      · exact (noLine _ hv).elim
      rw [R.agroup] at hv
      rw [R.baseG,← (Prod.mk.inj hv).2]
      exact hb k (R.slice g t k r j x hx hh)
    exact hF v hv he b
  · refine ⟨false,fun v hv hh => hF v hv ?_ _⟩
    rintro ⟨s|⟨g,t⟩,rfl⟩
    · exact noLine _ hv
    · exact hg ⟨g,t,hv,hh⟩

def fitted : Setting C B J E h :=
  w.repick (fun u c x => (R.one H w u c x).choose)

lemma suitable (u : Name C B E) (c : C) (x : Word h) (v : V)
    (hv : R.loc v = (w.a,u)) (hh : R.hit v (Name.axis P u c) x) :
    R.base (R.fitted H w) v ≠ u.1.pair ((R.fitted H w).pick u c x) := by
  unfold fitted
  rw [R.invariant H w _ v (congrArg Prod.fst hv)]
  exact (R.one H w u c x).choose_spec v hv hh

end Placement
end CriticalSets
