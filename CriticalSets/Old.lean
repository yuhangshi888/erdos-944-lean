import CriticalSets.Legal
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

open SimpleGraph

inductive Go : Room A J h r → Room A J h r → Prop
  | gs (g a x) (h : H.gs D.toChart g x) : Go (Q.many g a) (Q.one x)
  | gg (g a k t) (h : H.gg D.toChart g k) : Go (Q.many g a) (Q.many k t)
  | out (p) (a : Fin (2*s)) (x) (e : M.reach P D p x)
      (cut : inGrid p.2.2.1 → a.val < s) : Go (Q.many (H.emit p) a) x

lemma Go.src_core {v y} (h : Q.Go P D v y) : (loc v).2.2.2 = none ∧
    ∃ g a, v = Q.many g a := by
  cases h <;> exact ⟨Q.isCore _,_,_,rfl⟩

include hH
lemma different (g k) (e : H.gg D.toChart g k) (a t) :
    (Q.many g a).1 ≠ (Q.many k t).1 := by
  intro h
  have he : loc (Q.many k t) = loc (Q.many g a) :=
    Prod.ext (congrArg (fun i : I C B n => i.1) h.symm)
      (Prod.ext (congrArg (fun i => i.2.1) h.symm)
        (Prod.ext (congrArg (fun i => i.2.2) h.symm) ((Q.isCore _).trans (Q.isCore _).symm)))
  have hk := (Q.same_loc P D hH _ _).mpr he
  have hg := (Q.same_loc P D hH (Q.many g a) _).mpr rfl
  simp only [Q.loc_g,← D.gs] at hg hk
  exact Q.gg_diff P D hH e _ hg hk

lemma out_loc {p x} (a) (hp : M.reach P D p x) :
    (loc x).2.1 = (loc (Q.many (H.emit p) a)).2.1 + 1 := by
  rw [hp.1,Q.loc_g]; exact congrArg (·+1) (hH.port p).2.1.symm

lemma distinct {v y} (e : Q.Go P D v y) : v.1 ≠ y.1 := by
  cases e with
  | gg _ _ _ _ h => exact Q.different P D hH _ _ h _ _
  | gs g a x =>
    rw [show (Q.many g a).1 = _ from Q.place (.inr (g,a)),
      show (Q.one x).1 = _ from Q.place (.inl x)]
    simp [indexOf,homeS,homeG]
  | out p a _ hp =>
    intro h
    have eq := Q.out_loc P D hH a hp
    have he : (loc (Q.many (H.emit p) a)).2.1 = (loc y).2.1 := congrArg (fun i => i.2.1) h
    rw [he] at eq
    exact (by decide : ∀ x : Arm, x ≠ x+1) _ eq

def old : SimpleGraph (Room A J h r) where
  Adj x y := Q.Go P D x y ∨ Q.Go P D y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => Q.distinct P D hH (or_self_iff.mp h) rfl⟩

lemma block {v y} (h : (Q.old P D hH).Adj v y) : v.1 ≠ y.1 :=
  h.elim (Q.distinct P D hH) (fun e => (Q.distinct P D hH e).symm)

lemma upper (v b) {x y} (h : Q.Go P D x y)
    (he : Q.color P D hH v b x = Q.color P D hH v b y) :
    y = v ∧ ∃ a, x = Q.many (H.emit (fatal P D M v)) a ∧ (inGrid (loc v).2.2 → a.val < s) := by
  cases h with
  | gs g a z e =>
    rw [Q.own_s] at he
    obtain ⟨hn,hs⟩ := e.2.2 (Q.world P D hH v)
    rcases Q.own P D hH v b g a with hh|⟨hm,hc⟩
    · exact (hn (hh.symm.trans he)).elim
    exact (hc (he.trans (hs hm))).elim
  | gg g a k t e =>
    obtain ⟨⟨hn,hx⟩,_,hy⟩ := e.2.2.2.2 (Q.world P D hH v)
    rcases Q.own P D hH v b g a with hg|⟨hm,hc⟩ <;>
      rcases Q.own P D hH v b k t with hk|⟨hp,hd⟩
    · exact (hn (hg.symm.trans (he.trans hk))).elim
    · exact (hd (he.symm.trans (hg.trans (hy hp)))).elim
    · exact (hc (he.trans (hk.trans (hx hm)))).elim
    exact (Q.gg_diff P D hH e v hm hp).elim
  | out p a _ hp hc =>
    obtain ⟨rfl,rfl⟩ := Q.emission P D hH v b p a _ hp he
    exact ⟨rfl,a,rfl,hc⟩

lemma monochrome (v b) {x y} (h : Q.Go P D x y) (hv : x = v) :
    Q.color P D hH v b y = (D.target (loc v).2.2).z := by
  subst v
  cases h with
  | gs g a z e =>
    have hg := (Q.same_loc P D hH (Q.many g a) _).mpr rfl
    rw [Q.own_s]
    simp only [Q.loc_g,← D.gs,D.gridZ] at hg ⊢
    exact (e.2.2 _).2 hg
  | gg g a k t e =>
    have hg := (Q.same_loc P D hH (Q.many g a) _).mpr rfl
    simp only [Q.loc_g,← D.gs,D.gridZ] at hg ⊢
    rcases Q.own P D hH (Q.many g a) b k t with hk|⟨hm,_⟩
    · exact hk.trans ((e.2.2.2.2 _).1.2 hg)
    exact (Q.gg_diff P D hH e _ hg hm).elim
  | out p a _ hp =>
    let v := Q.many (H.emit p) a
    have ha := Q.target P D hH v
    have hx := Q.out_loc P D hH a hp
    have hi : (Q.world P D hH v).role (loc y).2.1 = 2 := by
      change _ = (1:Arm) + 1
      rw [hx,show (1:Arm)+1 = (Q.world P D hH v).role (loc v).2.1 + 1 from congrArg (·+1) ha.symm]
      unfold Row.role v; abel
    rw [Q.init_mid P D hH b hi,hp.1,Q.loc_g,← D.gs,D.gridZ]
    exact (hH.port p).2.2.1.symm

lemma back {x y z} (e : Q.Go P D x y) (f : (Q.old P D hH).Adj y z)
    (g : (Q.old P D hH).Adj z x) :
    Q.Go P D z x ∧ (loc x).2.1 = (loc z).2.1 + 1 := by
  have hn : ¬Q.Go P D x z := by
    intro he
    let b := fun _ : Room A J h r => false
    have hc := (Q.monochrome P D hH x b e rfl).trans (Q.monochrome P D hH x b he rfl).symm
    rcases f with f|f
    · exact g.ne (Q.upper P D hH x b f hc).1
    · exact (Q.distinct P D hH e) (congrArg Sigma.fst (Q.upper P D hH x b f hc.symm).1.symm)
  have h := g.resolve_right hn
  refine ⟨h,?_⟩
  cases h with
  | gs g a x =>
    obtain ⟨_,k,t,eq⟩ := Go.src_core Q P D e
    exact (by cases Q.put.injective eq)
  | gg g a k t h => exact (hn (.gg _ _ _ _ (gg_flip D h))).elim
  | out _ a _ hp => exact Q.out_loc P D hH a hp

lemma triangle : (Q.old P D hH).CliqueFree 3 := by
  have no {x y z} (e : Q.Go P D x y) (f : (Q.old P D hH).Adj y z)
      (g : (Q.old P D hH).Adj z x) : False := by
    have h : (Q.old P D hH).Adj x y := .inl e
    obtain ⟨a,eq⟩ := Q.back P D hH e f g
    obtain ⟨b,ez⟩ := Q.back P D hH a h f
    obtain ⟨_,ey⟩ := Q.back P D hH b g h
    rw [ez,ey] at eq
    exact (by decide : ∀ i : Arm, i ≠ i+1+1+1) _ eq
  intro u hu
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hu
  rcases hxy with e|e
  · exact no e hyz hxz.symm
  exact no e hxz hyz.symm

end MapTo
end CriticalSets.Rail
