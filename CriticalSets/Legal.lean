import CriticalSets.Survivors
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

namespace MapTo
variable (Q : MapTo M H s)
  (P : CriticalSets.Palette C J) (D : Plan C B) (hH : H.Sound D.toChart P)

include hH

lemma init_target {v x : Room A J h r} (b)
    (ht : (Q.world P D hH v).role (loc x).2.1 = 1) :
    Q.init P D hH v b x =
      (D.target (loc x).2.2).t ((Q.world P D hH v).atCell (loc x).1) := by
  simp only [init,ht,ite_eq_right (show (1:Arm) ≠ 0 by decide),
    ite_eq_right (show (1:Arm) ≠ 3 by decide)]
  split <;> exact (Q.raw_role P D hH _ _).1 ht

lemma init_mid {v x : Room A J h r} (b)
    (hi : (Q.world P D hH v).role (loc x).2.1 = 2) :
    Q.color P D hH v b x = (D.target (loc x).2.2).i := by
  have hn : loc x ≠ loc v := fun h => (by decide : (2:Arm) ≠ 1)
    (hi.symm.trans ((Q.same_loc P D hH v _).mpr h).1)
  rw [color,dite_eq_right hn]
  simp only [init,hi,ite_eq_right (show (2:Arm) ≠ 0 by decide),
    ite_eq_right (show (2:Arm) ≠ 3 by decide)]
  split <;> exact (Q.raw_role P D hH _ _).2.1 hi

lemma init_prev {v x : Room A J h r} (b)
    (hp : (Q.world P D hH v).role (loc x).2.1 = 3) :
    Q.color P D hH v b x ≠ (D.target (loc x).2.2).p := by
  have hn : loc x ≠ loc v := fun h => (by decide : (3:Arm) ≠ 1)
    (hp.symm.trans ((Q.same_loc P D hH v _).mpr h).1)
  rw [color,dite_eq_right hn]
  rcases x with ⟨i,x|⟨j,d,k,l⟩⟩
  · exact (Q.raw_role P D hH _ _).2.2 hp
  change (Q.world P D hH v).role i.2.1 = 3 at hp
  simp only [init,loc,Sum.elim_inr,hp,ite_eq_right (show (3:Arm) ≠ 0 by decide),ite_true]
  exact D.preAvoid _ _ _

def fatal (P : CriticalSets.Palette C J) (D : Plan C B) (M : Floor A J h r)
    (v : Room A J h r) : Port C (Label C B) n h r :=
  let t := D.target (loc v).2.2
  let c := t.t (.inl (loc v).2.2)
  dest (loc v) (M.layer v) c (M.home v (axis P t c))

omit hH [Fintype C] in
lemma fatal_reach (v : Room A J h r) : M.reach P D (fatal P D M v) v :=
  ⟨(src_dest _ _ _ _).symm,rfl,M.inside _ _⟩

lemma emission (v b p a x) (hp : M.reach P D p x)
    (e : Q.color P D hH v b (Q.many (H.emit p) a) = Q.color P D hH v b x) :
    x = v ∧ p = fatal P D M v := by
  let w := Q.world P D hH v
  have hs := Q.role_step P D hH hp v
  have hl : (loc x).2.2 = p.2.2.1 := congrArg (fun l => l.2.2) hp.1
  have hc : (loc x).1 = p.1 := congrArg Prod.fst hp.1
  obtain ⟨_,hi,hz,hb⟩ := hH.port p
  have ho := Q.own P D hH v b (H.emit p) a
  by_cases ht : w.role p.2.1 = 1
  · have hm : w.role (loc x).2.1 = 2 := by rw [hs,ht]; decide
    rw [Q.init_mid P D hH b hm,hl,← hz] at e
    rcases ho with eq|⟨_,hn⟩
    · have h := (hH.gFollows w (H.emit p)).1 (by rw [hi,ht])
      exact (hb _ (h.symm.trans ((eq.symm.trans e).trans hz))).elim
    exact (hn e).elim
  have he : H.group w (H.emit p) = Q.color P D hH v b x := by
    rcases ho with eq|⟨hm,_⟩
    · exact eq.symm.trans e
    exact (ht (hi ▸ hm.1)).elim
  by_cases hv : loc x = loc v
  · rw [color,dite_eq_left hv] at he
    obtain ⟨rfl,hc',hx⟩ := (Q.survivor P D hH v x hv).choose_spec.2.2 p hp he
    refine ⟨rfl,?_⟩
    unfold fatal
    dsimp only
    rw [← hc',← hx,hp.1,hp.2.1,dest_src]
  rcases arms (w.role p.2.1) with ha|ht'|hm|hb'
  · have hr : w.role (loc x).2.1 = 1 := by rw [hs,ha]; decide
    have hn : w.atCell p.1 ≠ .inl p.2.2.1 := fun h =>
      hv ((Q.same_loc P D hH v x).mp ⟨hr,by rw [hl,hc]; exact h⟩)
    rw [color,dite_eq_right hv,Q.init_target P D hH b hr,hc,hl] at he
    rcases p with ⟨c,i,u,j,z,l⟩
    rw [hH.send _ _ _ _ _ _ _ ha,signal,ite_eq_right hn] at he
    exact (P.left _ _ he).elim
  · exact (ht ht').elim
  · have hr : w.role (loc x).2.1 = 3 := by rw [hs,hm]; decide
    have hh := Q.init_prev P D hH b hr
    rw [hl] at hh
    rcases p with ⟨c,i,u,j,z,l⟩
    rw [hH.middle _ _ _ _ _ _ _ hm] at he
    exact (hh he.symm).elim
  · have hr : w.role (loc x).2.1 = 0 := by rw [hs,hb']; decide
    obtain ⟨hx,hy⟩ := Q.world_clear P D hH v p x hp hr
    rcases p with ⟨c,i,u,j,z,l⟩
    rw [hH.before _ _ _ _ _ _ _ hb',color,dite_eq_right hv] at he
    rcases x with ⟨t,x|⟨o,d,k,m⟩⟩
    · exact ((hx.resolve_right (not_not.mpr (congrArg Prod.snd hl.symm))) he.symm).elim
    change (t.2.2,some (o,d)) = u at hl
    subst u
    change w.role t.2.1 = 0 at hr
    change _ = Q.init P D hH v b _ at he
    rw [hy (by simp)] at he
    simp only [init,loc,Sum.elim_inr,show (Q.world P D hH v).role t.2.1 = 0 from hr,ite_true] at he
    exact (D.avoid t.2.2 o d _ he.symm).elim

lemma gg_diff {g k : G} (h : H.gg D.toChart g k) (v)
    (hg : (Q.world P D hH v).moving (H.gc g) (H.gi g) (D.grid (H.gt g))) :
    ¬(Q.world P D hH v).moving (H.gc k) (H.gi k) (D.grid (H.gt k)) := by
  intro hk
  have eq := (h.2.2.2.2 (Q.world P D hH v)).1.2 hg
  have et := (hH.gFollows (Q.world P D hH v) k).1 hk.1
  rw [hk.2,D.gridPlan] at et
  have hu := hg.2
  rw [h.2.1,hk.2] at hu
  have hq := Sum.inl.inj hu
  rw [D.gs,D.gs] at hq
  have ee : H.gt k = H.gt g := congrArg (fun i => i.1.1) hq
  rw [ee] at et
  exact (H.gt g).good (et.symm.trans eq)

omit hH [Fintype C] [Fintype J] in
lemma gg_flip {g k : G} (h : H.gg D.toChart g k) : H.gg D.toChart k g := by
  refine ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,?_,fun w => (h.2.2.2.2 w).symm⟩
  rcases h.2.2.2.1 with e|⟨t,e⟩
  · exact Or.inl e.symm
  exact Or.inr ⟨t,e.symm⟩

end MapTo
end CriticalSets.Rail
