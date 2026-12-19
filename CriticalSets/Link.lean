import CriticalSets.Tests

/-! A robust replacement for an inequality of two single vertices.
It is convenient to keep the two kinds of incidences separate. -/
noncomputable section
namespace CriticalSets
open scoped Classical

variable {C X B W : Type*}

/-- A group at b is joined to all groups along edge and to the single
vertex pin b. The latter is either a terminal or an auxiliary vertex. -/
structure LinkData (X B : Type*) where
  edge : B → B → Prop
  symm : ∀ {b b'}, edge b b' → edge b' b
  pin : B → Bool ⊕ X

def LinkData.Valid (L : LinkData X B) (p : Bool → C) (x : X → C) (c : B → C) : Prop :=
  (∀ b b', L.edge b b' → c b ≠ c b') ∧ ∀ b, c b ≠ Sum.elim p x (L.pin b)

structure Link (C X B : Type*) extends LinkData X B where
  separate : ∀ p x c, toLinkData.Valid (C := C) p x c → p false ≠ p true
  flex : ∀ (p : Bool → C), p false ≠ p true → ∀ target : Option B,
    ∃ x c, toLinkData.Valid p x c ∧ ∀ b, target = some b →
      ∀ y, edge b y → c y = Sum.elim p x (pin b)

namespace Tests

variable [Fintype C] (z : Bool ↪ C) (M : Mesh C W)

def data : LinkData (Extras C) (Test z × W) where
  edge b b' := b.1 = b'.1 ∧ M.edge b.2 b'.2
  symm h := ⟨h.1.symm, M.symm h.2⟩
  pin b := input z b.1 (M.peak b.2)

def link : Link C (Extras C) (Test z × W) where
  toLinkData := data z M
  separate p x c h := by
    apply force z p x
    intro t a ha
    have hp : ∀ i j, M.edge i j → c (t,i) ≠ c (t,j) :=
      fun i j hij => h.1 (t,i) (t,j) ⟨rfl,hij⟩
    obtain ⟨w,hw⟩ := M.full (fun i => c (t,i)) hp a
    exact h.2 (t,w) (hw.trans (ha (M.peak w)).symm)
  flex p hp target := by
    have h : ∃ x : Extras C → C, (∀ t, Mixed (vector z p x t)) ∧
        ∀ t w, target = some (t,w) → Function.Injective (vector z p x t) := by
      cases target with
      | none => exact ⟨_,balanced_mixed z p hp (Equiv.refl _),by simp⟩
      | some pair =>
        obtain ⟨x,hx,hf⟩ := special z p hp pair.1
        refine ⟨x,hx,?_⟩
        rintro t w h
        rw [Option.some.inj h] at hf
        exact hf
    obtain ⟨x,hx,hf⟩ := h
    have hu : ∀ t : Test z, ∃ f : W → C,
        (∀ u v, M.edge u v → f u ≠ f v) ∧
        (∀ u, f u ≠ vector z p x t (M.peak u)) ∧
        ∀ w, target = some (t,w) → ∀ y, M.edge w y → f y = vector z p x t (M.peak w) := by
      intro t
      by_cases ht : ∃ w, target = some (t,w)
      · obtain ⟨w,hwt⟩ := ht
        have hi := hf t w hwt
        refine ⟨fun u => vector z p x t (M.valley w u),
          fun u v e => hi.ne (M.sound w u v e),fun u => hi.ne (M.different w u),?_⟩
        intro v hv y hy
        have he : w = v := congrArg Prod.snd (Option.some.inj (hwt.symm.trans hv))
        subst v
        exact congrArg (vector z p x t) (M.around w y hy)
      · obtain ⟨g,hg,hg'⟩ := different_injection _ (hx t)
        exact ⟨fun u => g (M.peak u), fun u v e => hg.ne (M.proper u v e),
          fun u => hg' _,fun w hw => (ht ⟨w,hw⟩).elim⟩
    choose f f₁ f₂ f₃ using hu
    refine ⟨x,fun b => f b.1 b.2, ⟨?_,fun b => f₂ b.1 b.2⟩,?_⟩
    · rintro ⟨t,u⟩ ⟨s,v⟩ ⟨(h : t = s),e⟩
      subst s
      exact f₁ t u v e
    · rintro ⟨t,u⟩ h ⟨s,v⟩ ⟨(he : t = s),e⟩
      subst s
      exact f₃ t u h v e

end Tests

namespace Link

/-- A profile for all copies of one edge replacement. Its input includes
the ordered endpoint colours, and possibly one group to free. -/
structure State (L : Link C X B) (p : Bool → C) (t : Option B) where
  x : X → C
  c : B → C
  ok : L.Valid p x c
  vary : ∀ b, t = some b → ∀ y, L.edge b y → c y = Sum.elim p x (L.pin b)

def realize (L : Link C X B) (p : Bool → C) (hp : p false ≠ p true) (t : Option B) :
    L.State p t :=
  let h := L.flex p hp t
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩

end Link
end CriticalSets
