import CriticalSets.Pins
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}
variable (P : Palette C J) (D : Chart C U B) (L : Link C X B) (hR : 0 < R)

variable [Fintype C] [Fintype U]

omit [Fintype U] in
lemma table_links (f : SId C U J X n h R → C) (g : GId C U J B n h R r → C)
    (hs : ∀ y x, (system P D L hR n h r).gs D y x → g y ≠ f x)
    (hg : ∀ y z, (system P D L hR n h r).gg D y z → g y ≠ g z) :
    Respect (fun p x => f (.inl (p,x))) := by
  intro p t x y z hj hd
  let w : W C U J n h R := ⟨p,t,⟨(x,y),hd⟩,z,hj⟩
  apply L.separate (fun b => f (w.tip b)) (fun a => f (.inr (w,a))) (fun b => g (.inl (w,b)))
  refine ⟨fun a b e => hg _ _ (wire_edge P D L hR w a b e),fun k => ?_⟩
  have H := hs _ _ (wire_pin P D L hR w k)
  rw [W.pin] at H
  cases e : L.pin k <;> rw [e] at H <;> exact H

omit [Fintype U] in
lemma listed (f : SId C U J X n h R → C) (g : GId C U J B n h R r → C)
    (hs : ∀ y x, (system P D L hR n h r).gs D y x → g y ≠ f x)
    (π : Equiv.Perm C) (a : Arm) (c : Cell n) (u : U) (l : Address J (h+1))
    (dec : ∀ (i : Cell h) (k : Width R i.val) (j : J) (x : Key C U),
      π (f (.inl ((c,⟨i,k⟩,u,j),x))) = Ctrl.read x a (.inl u) (fun _ => l j i))
    (j : Cell r) (y : Place C h) :
    allowed P (D.target u) j y (l (useJ P (D.target u) y) (index y).1)
      (π (g (.inr (c,a,u,j,y)))) := by
  by_contra hn
  let z := π (g (.inr (c,a,u,j,y)))
  have he := π.injective.ne (hs _ _ (gs_pin P D L hR c a u j y z))
  have hd := dec (index y).1 (compress R (index y)).2 (useJ P (D.target u) y) (req P D a u j y z)
  apply he
  refine Eq.trans ?_ hd.symm
  simp only [req,Ctrl.read,Ctrl.mode,dite_true,Sum.elim_inl,permit,ite_true,z,hn,ite_false]

omit [Fintype C] [Fintype U] in
lemma ink_equal {x y : SId C U J X n h R} (he : sf x = sf y) :
    ink L x = ink L y ∧ (sp x).2.2 = (sp y).2.2 := by
  rcases x with ⟨p,k⟩|⟨w,a⟩ <;> rcases y with ⟨t,z⟩|⟨v,m⟩ <;> simp [sf,W.info] at he
  · exact ⟨congrArg keyInk he.2,he.1⟩
  simp only [ink,sp,he.2,he.1.2.2.2.1,he.1.1,and_self]

theorem sound (hq : 3 ≤ card C) (u₀ : U) :
    (system P D L hR n h r).Sound D P := by
  constructor
  · exact sInj
  · exact gInj hR
  · exact fun w x => (ink L x).obey P D w (sp x)
  · rintro w (⟨e,k⟩|⟨c,i,u,j,y⟩)
    · exact (Cable.main L e.e k).obey P D w e.p
    exact obey_tree _ _ _ _ _ _ _ _ _
  · intros; rfl
  · rintro w p (⟨e,k⟩|⟨c,i,u,j,y⟩) ha
    · rfl
    change w.role i = 0 at ha
    simp only [system,Sum.elim_inr,tree,show (w.alter p).role i = 0 from ha,ha,ite_true]; rfl
  · intro w x ha
    obtain ⟨b,hb⟩ := (ink L x).miss P D w (sp x) ha
    refine ⟨b,fun y ey he => ?_⟩
    obtain ⟨hi,hp⟩ := ink_equal L (x:=x) (y:=y) (Prod.mk.inj he).1
    change (ink L y).apply D w (sp y) ≠ sample P (ink L y).i (ink L y).f (sp y).2.2.1 b
    rw [← hi,← hp]
    exact hb _ ey.symm hp.symm
  · rintro w (⟨e,k⟩|⟨c,i,u,j,y⟩) ha
    · obtain ⟨b,hb⟩ := (Cable.main L e.e k).miss P D w e.p ha
      refine ⟨b,?_⟩
      rintro (⟨v,m⟩|p) ey he <;> have hd := (Prod.mk.inj he).1 <;>
        simp [system,gf,W.info] at hd
      change (Cable.main L v.e m).apply D w v.p ≠
        sample P (Cable.main L v.e m).i (Cable.main L v.e m).f v.p.2.2.1 b
      rw [← hd.2,← hd.1.2.2.2.1,← hd.1.1]
      exact hb _ ey.symm hd.1.1.symm
    obtain ⟨b,hb⟩ := avoid_paint P (D.target u) u hq (w.atCell c) w.layer w.l y
    refine ⟨b,?_⟩
    rintro (⟨e,k⟩|⟨d,f,t,m,z⟩) ey he <;> have hd := (Prod.mk.inj he).1 <;>
      simp [system,gf] at hd ey ha
    obtain ⟨rfl,rfl,hz⟩ := hd
    change c = d at ey
    subst d
    change tree P (D.target u) u D w c i m z ≠ (treeTag (B:=B) P (D.target u) z).pair b
    rw [tree,ite_eq_left ha,treeTag]
    split <;> exact hb z m hz (Prod.mk.inj he).2
  · rintro ⟨c,i,u,j,z,x⟩ ⟨d,f,t,k,y,s⟩ he
    simpa [system,output,leaf,Branch.leaf] using he
  · intro p
    exact ⟨rfl,rfl,rfl,fun _ => P.left _ _⟩
  · intro w c i u j z x ha
    change tree P _ _ D w c i j (leaf z x) = _
    rw [tree,ite_eq_left ha]
    exact node_leaf _ _ _ _ _ _ _ _ _
  · intro w c i u j z x hi
    exact (obey_tree P (D.target u) u D w c i j (leaf z x)).2.1 hi
  · intro w c i u j z x hp
    change tree P (D.target u) u D w c i j (leaf z x) = _
    rw [tree_before _ _ _ _ _ _ _ _ hp]
    simp only [leaf,earlier,Branch.pad_leaf]; rw [ite_eq_left (show (Branch.leaf x).1.val = h from rfl)]
  · intro f g hs hg
    obtain ⟨π,a,c,u,l,hd⟩ := decode hq (table_links P D L hR f g hs hg) u₀ P.j₀
    obtain ⟨j,hj,hc⟩ := every_color P (D.target u) l
      (fun j y => π (g (.inr (c,a,u,j,y)))) (listed P D L hR f g hs π a c u l hd)
      (fun _ _ _ _ he => π.injective.ne (hg _ _ (gg_edge P D L hR c a u he)))
    exact ⟨π,c,a,u,j,fun p i => l p i.castSucc,hj,hc⟩
end CriticalSets.Rail
