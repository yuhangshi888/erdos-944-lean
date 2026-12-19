import CriticalSets.Obstruction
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

lemma target_edge (v b x y)
    (ht : (Q.world P D hH v).role (loc x).2.1 = 1)
    (hu : (Q.world P D hH v).role (loc y).2.1 = 1)
    (hc : (loc x).1 = (loc y).1) (hn : loc x ≠ loc y)
    (hts : ∀ f, (D.target (loc x).2.2).t f ≠ (D.target (loc y).2.2).t f)
    (zx : (D.target (loc y).2.2).t (.inl (loc x).2.2) = (D.target (loc x).2.2).z)
    (zy : (D.target (loc x).2.2).t (.inl (loc y).2.2) = (D.target (loc y).2.2).z) :
    Q.color P D hH v b x ≠ Q.color P D hH v b y := by
  by_cases e : loc x = loc v
  · have he := ((Q.same_loc P D hH v x).mpr e).2
    have hy : loc y ≠ loc v := fun h => hn (e.trans h.symm)
    have hc' : Q.color P D hH v b y = Q.init P D hH v b y := by rw [color,dite_eq_right hy]
    rw [hc',Q.init_target P D hH b hu,← hc,he,zx]
    exact Q.nonbase P D hH v b x e
  rw [color,dite_eq_right e,Q.init_target P D hH b ht,hc]
  by_cases f : loc y = loc v
  · rw [((Q.same_loc P D hH v y).mpr f).2,zy]
    exact (Q.nonbase P D hH v b y f).symm
  rw [color,dite_eq_right f,Q.init_target P D hH b hu]
  exact hts _

lemma off_target (v b) (i : I C B n) (hn : (Q.world P D hH v).role i.2.1 ≠ 1) (x : Regular.Block (A i) (Tank J h r)) :
    Q.color P D hH v b ⟨i,x⟩ = Q.init P D hH v b ⟨i,x⟩ :=
  by rw [color,dite_eq_right (fun e => hn (((Q.same_loc P D hH v ⟨i,x⟩).mpr e).1))]

lemma pond_edge (v b i j k u y) (he : Next j k) :
    Q.color P D hH v b (pool i j u) ≠ Q.color P D hH v b (pool i k y) := by
  rcases arms ((Q.world P D hH v).role i.2.1) with ha|ht|hi|hp
  · have h := Q.off_target P D hH v b i (by rw [ha]; decide)
    unfold pool
    rw [h,h]
    simp only [init,loc,Sum.elim_inr,ha,ite_true]
    exact D.activeProper _ _ _ _ _ he
  · apply Q.target_edge P D hH v b (pool i j u) (pool i k y) ht ht rfl
    · intro hh
      have e : j = k := (Prod.mk.inj (Option.some.inj
        (congrArg (fun l => l.2.2.2) hh))).1
      exact (by unfold Next; decide : ∀ a, ¬Next a a) _ (e ▸ he)
    · exact fun f => D.cycle _ _ _ _ _ f he
    · exact D.free _ _ _ _ _ he
    exact D.free _ _ _ _ _ he.symm
  · rw [Q.init_mid P D hH b (x:=pool i j u) hi,Q.init_mid P D hH b (x:=pool i k y) hi]
    exact D.cycleI _ _ _ _ _ he
  · have h := Q.off_target P D hH v b i (by rw [hp]; decide)
    unfold pool
    rw [h,h]
    simp only [init,loc,Sum.elim_inr,hp,ite_eq_right (show (3:Arm) ≠ 0 by decide),ite_true]
    exact D.preProper _ _ _ he

lemma supply (v) (σ : ∀ _i : I C B n, Tank J h r → Option (Batch C E F h)) :
    ∃ b : Room A J h r → Bool, ∀ i (x : A i) y,
      σ i y = some (Q.classOf i x) →
      Q.color P D hH v b (core i x) ≠ Q.color P D hH v b (pool i 0 y) := by
  let w := Q.world P D hH v
  have choice (i : I C B n) (y : Tank J h r) :
      ∃ d, ∀ x : A i, w.role i.2.1 = 0 → σ i y = some (Q.classOf i x) →
        Q.raw P D w (core i x) ≠ (D.target (main i.2.2)).pair d := by
    by_cases ha : w.role i.2.1 = 0
    · obtain ⟨d,hd⟩ := Q.miss_batch P D hH w (atSite i) ((σ i y).getD none) ha
      exact ⟨d,fun x _ he => hd (core i x) rfl (by rw [he]; rfl)⟩
    exact ⟨false,fun _ h => (ha h).elim⟩
  choose f hf using choice
  let b : Room A J h r → Bool := fun a => Sum.elim (fun _ => false) (fun p => f a.1 p.2) a.2
  refine ⟨b,?_⟩
  intro i x y e
  rcases arms (w.role i.2.1) with ha|ht|hi|hp
  · have hn := Q.off_target P D hH v b i (show w.role i.2.1 ≠ 1 by rw [ha]; decide)
    unfold core pool
    rw [hn,hn]
    simp only [init,loc,Sum.elim_inr,Sum.elim_inl,show (Q.world P D hH v).role i.2.1 = 0 from ha,
      ite_true,D.active0]
    exact hf i y x ha e
  · exact Q.target_edge P D hH v b (core i x) (pool i 0 y) ht ht rfl
      (by intro e; cases congrArg (fun l => l.2.2.2) e)
      (D.between i.2.2 y.1) (D.zMain _ _) (D.zPond _ _)
  · rw [Q.init_mid P D hH b (x:=core i x) hi,Q.init_mid P D hH b (x:=pool i 0 y) hi]
    exact D.betweenI _ _
  · have hn := Q.off_target P D hH v b i (show w.role i.2.1 ≠ 1 by rw [hp]; decide)
    rw [show Q.color P D hH v b (pool i 0 y) = _ from hn (.inr (0,y))]
    simp only [init,loc,Sum.elim_inr,show (Q.world P D hH v).role i.2.1 = 3 from hp,
      ite_eq_right (show (3:Arm) ≠ 0 by decide),ite_true,D.pre0]
    exact Q.init_prev P D hH b (x:=core i x) hp

lemma palette (q : ℕ) (e : C ≃ Fin q) (v) (ok : Room A J h r → Room A J h r → Prop)
    (legal : ∀ b x y, ok x y → (Q.old P D hH).Adj x y →
      Q.color P D hH v b x ≠ Q.color P D hH v b y) :
    Regular.Palette (Q.old P D hH) Q.classOf q ok := by
  intro σ
  obtain ⟨b,hb⟩ := Q.supply P D hH v σ
  exact ⟨e ∘ Q.color P D hH v b,fun _ _ a h => e.injective.ne (legal _ _ _ a h),
    fun _ _ _ _ _ h _ => e.injective.ne (Q.pond_edge P D hH v b _ _ _ _ _ h),
    fun _ _ _ h _ => e.injective.ne (hb _ _ _ h)⟩

lemma holes (q : ℕ) (e : C ≃ Fin q) (v) :
    Regular.Palette (Q.old P D hH) Q.classOf q (fun x y => x ≠ v ∧ y ≠ v) := by
  apply Q.palette P D hH q e v
  rintro b x y ⟨hx,hy⟩ (h|h) he
  · exact hy (Q.upper P D hH v b h he).1
  exact hx (Q.upper P D hH v b h he.symm).1

end MapTo
end CriticalSets.Rail
