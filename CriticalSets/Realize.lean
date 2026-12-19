import CriticalSets.Triangle
import CriticalSets.Parameters

/-! The finite simple graph and resistance to arbitrary edge deletions.
Every required edge satisfies the orientation rules for triangle-freeness
and the compatibility conditions with the punctured colourings. -/

noncomputable section
namespace CriticalSets.Placement
open SimpleGraph
open scoped Classical
variable {C B J S G V : Type} {E h m q : ℕ}
variable {P : Palette C J} {D : Design C B J E h S G}
variable (R : Placement P D V m) (H : D.Valid P)

/-- If fewer than m edges are deleted then each group has a member
whose incident edges to vertices outside that group all survive. -/
lemma member (F : Finset (Sym2 V)) (hf : F.card < m) (g : G) :
    ∃ t : Fin m, ∀ y, (∀ r, R.put (.inr (g,r)) ≠ y) →
      s(R.put (.inr (g,t)), y) ∉ F := by
  by_contra! he
  choose y hy hF using he
  let e : Fin m → F := fun t => ⟨s(R.put (.inr (g,t)), y t), hF t⟩
  have hi : Function.Injective e := by
    intro t r htr
    rcases Sym2.eq_iff.mp (congrArg Subtype.val htr :
        s(R.put (.inr (g,t)), y t) = s(R.put (.inr (g,r)), y r)) with h|h
    · exact (Prod.mk.inj (Sum.inr.inj (R.put.injective h.1))).2
    · exact (hy r t h.1).elim
  have hle := Fintype.card_le_of_injective e hi
  rw [Fintype.card_fin,Fintype.card_coe] at hle
  exact hf.not_ge hle

lemma incompatible (F : Finset (Sym2 V)) (hf : F.card < m)
    (f : (R.graph H |>.deleteEdges ↑F).Coloring C) : False := by
  choose t ht using R.member F hf
  let v : G → V := fun g => R.put (.inr (g,t g))
  have different : ∀ g y, (∀ r, R.put (.inr (g,r)) ≠ y) →
      R.arrow H (v g) y → (∀ x, v g ≠ x → y ≠ x → R.paint H x (v g) ≠ R.paint H x y) →
      f (v g) ≠ f y := by
    intro g y he ha hp
    exact f.valid (deleteEdges_adj.mpr ⟨⟨he _,.inl ha,hp⟩,ht _ _ he⟩)
  let singles := fun s => f (R.put (.inl s))
  let groups := fun g => f (v g)
  have hr : D.Respect singles groups := by
    constructor
    · intro g s hgs
      apply different g (R.put (.inl s)) _ (R.arrowGS H _ _ _ hgs) (fun x _ _ => R.honorGS H x _ _ _ hgs)
      intro r e
      cases R.put.injective e
    · intro g k hgg
      apply different g (v k) _ (R.arrowGG H _ _ _ _ hgg) (fun x _ _ => R.honorGG H x _ _ _ _ hgg)
      intro r e
      have eg : g = k := (Prod.mk.inj (Sum.inr.inj (R.put.injective e))).1
      subst k
      exact (hgg (R.world H (v g))).1.1 rfl
  obtain ⟨π,a,u,l,he⟩ := H.force _ _ hr
  obtain ⟨y,hy,hh⟩ := R.full (a+1) u l
  let c := π (f y)
  let g := D.emit a u c (l (Name.axis P u c))
  have hne : ∀ r, R.put (.inr (g,r)) ≠ y := by
    intro r e
    have hloc := congrArg R.loc e
    rw [R.agroup,hy] at hloc
    have ha := (Prod.mk.inj hloc).1
    rw [show D.go g = a from H.emitted _ _ _ _] at ha
    exact (by decide : (1 : Arm) ≠ 0) (add_eq_left.mp ha.symm)
  exact different g y hne (R.arrowOut H _ _ _ _ _ _ hy) (fun x _ hx => R.output H x _ _ _ _ _ _ hx hy (hh c))
    (π.injective (he c))

theorem qualifies [Nonempty V] (eq : Fin q ≃ C) (hm : 0 < m) :
    Qualifies (R.graph H) q m := by
  apply qualifies_of_punctures _ hm
  · intro F hf h
    obtain ⟨f⟩ := h
    exact R.incompatible H F hf
      (Coloring.mk (fun y => eq (f y)) (fun he => eq.injective.ne (f.valid he)))
  · intro x
    exact ⟨fun y => eq.symm (R.paint H x y),
      fun _ _ hv hy he => eq.symm.injective.ne (he.2.2 x hv hy)⟩

end CriticalSets.Placement
