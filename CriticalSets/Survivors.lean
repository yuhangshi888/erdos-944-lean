import CriticalSets.Selection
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

lemma role_step {p : Port C (Label C B) n h r} {x : Room A J h r}
    (hx : M.reach P D p x) (v : Room A J h r) :
    (Q.world P D hH v).role (loc x).2.1 = (Q.world P D hH v).role p.2.1 + 1 := by
  rw [hx.1]; change _ + 1 - _ = _ - _ + 1; abel

omit hH [Fintype C] in
lemma missing (v x : Room A J h r) (he : loc x = loc v) (hne : x ≠ v)
    (ht : ¬(D.target (loc x).2.2).thin) :
    ∃ c, c ≠ (D.target (loc x).2.2).z ∧
      (¬lit (D.target (loc x).2.2) c (M.layer x) (M.layer v) ∨
      ¬M.hit x (axis P (D.target (loc x).2.2) c) (M.home v (axis P (D.target (loc x).2.2) c))) := by
  let t := D.target (loc x).2.2
  rcases lt_trichotomy (M.layer x) (M.layer v) with hl|hl|hl
  · refine ⟨t.v,t.vz,Or.inl ?_⟩
    exact fun h => hl.not_ge ((h.resolve_left ht).2 rfl)
  · obtain ⟨j,hj⟩ := M.apart he.symm hl.symm hne.symm
    obtain ⟨c,hc,ha⟩ := P.covers t.z j
    refine ⟨c,hc,Or.inr ?_⟩
    rw [axis,ite_eq_right ht,ha]; exact hj
  exact ⟨t.u,t.uz,Or.inl fun h => hl.not_ge ((h.resolve_left ht).1 rfl)⟩

lemma survivor (v x : Room A J h r) (he : loc x = loc v) :
    ∃ c, c ≠ (D.target (loc x).2.2).z ∧
      ((D.target (loc x).2.2).thin → c = (D.target (loc x).2.2).t (.inl (loc x).2.2)) ∧
      ∀ p, M.reach P D p x → H.group (Q.world P D hH v) (H.emit p) = c →
        x = v ∧ p.2.2.2.2.1 = (D.target (loc x).2.2).t (.inl (loc x).2.2) ∧
        p.2.2.2.2.2 = M.home v (axis P (D.target (loc x).2.2) p.2.2.2.2.1) := by
  let t := D.target (loc x).2.2
  have sig (p : Port C (Label C B) n h r) (hp : M.reach P D p x) :
      H.group (Q.world P D hH v) (H.emit p) =
        if lit t p.2.2.2.2.1 (M.layer x) (M.layer v) ∧
          p.2.2.2.2.2 = M.home v (axis P t p.2.2.2.2.1) then p.2.2.2.2.1 else t.z := by
    obtain ⟨h₁,h₂⟩ := (Q.same_loc P D hH v x).mpr he
    have hr := Q.role_step P D hH hp v
    rw [h₁] at hr
    have ha : (Q.world P D hH v).role p.2.1 = 0 := by
      exact add_right_cancel (hr.symm.trans (zero_add _).symm)
    rcases p with ⟨c,i,u,j,z,k⟩
    rw [hH.send _ _ _ _ _ _ _ ha,signal]
    have ht : (loc x).2.2 = u := congrArg (fun l => l.2.2) hp.1
    have hv : (loc x).1 = c := congrArg Prod.fst hp.1
    rw [hv,ht] at h₂
    rw [ite_eq_left h₂]
    unfold t
    rw [ht,hp.2.1]
    rfl
  by_cases h : x = v ∨ t.thin
  · refine ⟨t.t (.inl (loc x).2.2),D.good _,fun _ => rfl,?_⟩
    intro p hp hc
    rw [sig p hp] at hc
    split at hc
    · rename_i hk
      refine ⟨h.elim id (fun ht => ?_),hc,hk.2⟩
      apply M.narrow D he ht (j:=axis P t p.2.2.2.2.1) _ (M.inside v _)
      rw [← hk.2]; unfold t; rw [show (loc x).2.2 = p.2.2.1 from congrArg (fun l => l.2.2) hp.1]
      exact hp.2.2
    exact (D.good _ hc.symm).elim
  obtain ⟨c,hc,hm⟩ := missing P D v x he (not_or.mp h).1 (not_or.mp h).2
  refine ⟨c,hc,fun ht => (h (.inr ht)).elim,?_⟩
  intro p hp hx
  rw [sig p hp] at hx
  split at hx
  · rename_i hk
    subst c
    apply False.elim
    apply hm.elim (fun a => a hk.1)
    intro e
    apply e
    rw [← hk.2]
    have hu : (loc x).2.2 = p.2.2.1 := congrArg (fun l => l.2.2) hp.1
    rw [hu]
    exact hp.2.2
  exact (hc hx.symm).elim

abbrev Colour (C B : Type) (n : ℕ) := I C B n → Bool

def init (v : Room A J h r) (b : Room A J h r → Bool) (x : Room A J h r) :=
  let w := Q.world P D hH v
  match (loc x).2.2.2 with
  | none => Q.raw P D w x
  | some (j,_) =>
    if w.role (loc x).2.1 = 0 then D.active (loc x).2.2.1 j (b x)
    else if w.role (loc x).2.1 = 3 then D.pre (loc x).2.2.1 j
    else Q.raw P D w x

def color (v : Room A J h r) (b : Room A J h r → Bool) (x : Room A J h r) :=
  if e : loc x = loc v then (Q.survivor P D hH v x e).choose else Q.init P D hH v b x

lemma nonbase (v b x) (he : loc x = loc v) :
    Q.color P D hH v b x ≠ (D.target (loc x).2.2).z := by
  rw [color,dite_eq_left he]; exact (Q.survivor P D hH v x he).choose_spec.1

lemma own (v b g a) :
    Q.color P D hH v b (Q.many g a) = H.group (Q.world P D hH v) g ∨
    ((Q.world P D hH v).moving (H.gc g) (H.gi g) (D.grid (H.gt g)) ∧
     Q.color P D hH v b (Q.many g a) ≠ (H.gt g).z) := by
  by_cases he : loc (Q.many g a) = loc v
  · have hn := Q.nonbase P D hH v b _ he
    have hm := (Q.same_loc P D hH v _).mpr he
    simp only [Q.loc_g,← D.gs,D.gridZ] at hn hm
    exact Or.inr ⟨hm,hn⟩
  left
  rw [color,dite_eq_right he,init]
  simp only [Q.loc_g,main,Q.raw_g]

lemma own_s (v b x) :
    Q.color P D hH v b (Q.one x) = H.single (Q.world P D hH v) x := by
  by_cases he : loc (Q.one x) = loc v
  · have ht : (D.target (loc (Q.one x)).2.2).thin := by
      rw [Q.loc_s,← D.ls]; exact D.lineThin _
    obtain ⟨hr,hm⟩ := (Q.same_loc P D hH v _).mpr he
    have h := (Q.raw_role P D hH (Q.world P D hH v) (Q.one x)).1 hr
    rw [Q.raw_s,hm] at h
    rw [color,dite_eq_left he]
    exact ((Q.survivor P D hH v _ he).choose_spec.2.1 ht).trans h.symm
  rw [color,dite_eq_right he,init]
  simp only [Q.loc_s,main,Q.raw_s]

end MapTo
end CriticalSets.Rail
