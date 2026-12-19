import CriticalSets.Embedding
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
lemma miss_batch (w : Row C (Label C B) J n h r) (i : SiteId C B n) (b : Batch C E F h)
    (ha : w.role i.2.1 = 0) : ∃ d, ∀ x, loc x = i → Q.key x = b →
      Q.raw P D w x ≠ (D.target i.2.2).pair d := by
  by_cases hx : ∃ x, loc (Q.put x) = i ∧ batchOf H x = b
  · obtain ⟨x|⟨g,a⟩,rfl,rfl⟩ := hx
    · rw [show Q.put (.inl x) = Q.one x from rfl,Q.loc_s] at ha ⊢
      obtain ⟨d,hd⟩ := hH.sAvoid w x ha
      refine ⟨d,fun y he hy => ?_⟩
      by_cases h : ∃ u, Q.put u = y
      · obtain ⟨u|t,rfl⟩ := h <;> rw [Q.key_put] at hy <;> simp [batchOf] at hy
        rw [Q.where_at] at he
        rw [← D.ls,D.linePair]
        have hf : H.st u = H.st x := congrArg (fun v => v.2.2.1.1) he
        rw [← hf]
        exact (Q.raw_s P D w u).symm ▸ hd u (congrArg Prod.fst he).symm (Prod.ext hy.1.symm hy.2.symm)
      rw [Q.key_empty h] at hy; contradiction
    rw [show Q.put (.inr (g,a)) = Q.many g a from rfl,Q.loc_g] at ha ⊢
    obtain ⟨d,hd⟩ := hH.gAvoid w g ha
    refine ⟨d,fun y he hy => ?_⟩
    by_cases h : ∃ u, Q.put u = y
    · obtain ⟨u|⟨k,t⟩,rfl⟩ := h <;> rw [Q.key_put] at hy <;> simp [batchOf] at hy
      rw [Q.where_at] at he
      rw [← D.gs,D.gridPair]
      have hf : H.gt k = H.gt g := congrArg (fun v => v.2.2.1.1) he
      rw [← hf]
      exact (Q.raw_g P D w k t).symm ▸ hd k (congrArg Prod.fst he).symm (Prod.ext hy.1.symm hy.2.symm)
    rw [Q.key_empty h] at hy; contradiction
  refine ⟨false,fun y he hy => ?_⟩
  have h : ¬∃ z, Q.put z = y := by
    rintro ⟨z,rfl⟩
    rw [Q.key_put] at hy
    exact hx ⟨z,he,hy⟩
  rw [Q.raw_empty P D w h,he]
  simp only [blank,ha,ite_eq_right (show (0:Arm) ≠ 1 by decide),
    ite_eq_right (show (0:Arm) ≠ 2 by decide),ite_eq_right (show (0:Arm) ≠ 3 by decide)]
  exact P.away_ne _ _

lemma clear (w : Row C (Label C B) J n h r) (p : Port C (Label C B) n h r) :
    ∃ d, ∀ x, M.reach P D p x → w.role (loc x).2.1 = 0 →
      (Q.raw P D w x ≠ (D.target p.2.2.1).pair d ∨ p.2.2.1.2 ≠ none) ∧
      (p.2.2.1.2 ≠ none → d = false) := by
  by_cases h : p.2.2.1.2 = none
  swap
  · exact ⟨false,fun _ _ _ => ⟨Or.inr h,fun _ => rfl⟩⟩
  by_cases hx : ∃ a, M.reach P D p (Q.put a) ∧ w.role (loc (Q.put a)).2.1 = 0
  · obtain ⟨a,ha,he⟩ := hx
    rw [ha.1] at he
    obtain ⟨d,hd⟩ := Q.miss_batch P D hH w (src p) (Q.key (Q.put a)) he
    refine ⟨d,fun y hy hz => ⟨Or.inl ?_,fun hn => (hn h).elim⟩⟩
    by_cases e : ∃ b, Q.put b = y
    · exact hd _ hy.1 (Q.sliceKey (hy.1.trans ha.1.symm) (hy.2.1.trans ha.2.1.symm)
        hy.2.2 ha.2.2 e ⟨a,rfl⟩)
    rw [Q.raw_empty P D w e]
    simp only [blank,hz,ite_eq_right (show (0:Arm) ≠ 1 by decide),
      ite_eq_right (show (0:Arm) ≠ 2 by decide),ite_eq_right (show (0:Arm) ≠ 3 by decide)]
    rw [hy.1]; exact P.away_ne _ _
  refine ⟨false,fun y hy hz => ⟨Or.inl ?_,fun hn => (hn h).elim⟩⟩
  have e : ¬∃ b, Q.put b = y := by
    rintro ⟨b,rfl⟩; exact hx ⟨b,hy,hz⟩
  rw [Q.raw_empty P D w e]
  simp only [blank,hz,ite_eq_right (show (0:Arm) ≠ 1 by decide),
    ite_eq_right (show (0:Arm) ≠ 2 by decide),ite_eq_right (show (0:Arm) ≠ 3 by decide)]
  rw [hy.1]; exact P.away_ne _ _
def start (M : Floor A J h r) (v : Room A J h r) : Row C (Label C B) J n h r :=
  ⟨⟨(loc v).2.1-1,(loc v).1,(loc v).2.2,M.home v⟩,M.layer v,fun _ => false⟩

def world (v : Room A J h r) :=
  let w := start M v
  w.alter (fun p => (Q.clear P D hH w p).choose)
omit hH in
abbrev atSite (i : I C B n) := (i.1,i.2.1,main i.2.2)

lemma same_loc (v x : Room A J h r) :
    (Q.world P D hH v).moving (loc x).1 (loc x).2.1 (loc x).2.2 ↔ loc x = loc v := by
  change (loc x).2.1 - ((loc v).2.1 - 1) = 1 ∧
    flag (loc v).1 (loc x).1 (loc v).2.2 = .inl (loc x).2.2 ↔ _
  rw [sub_sub_eq_add_sub,add_sub_right_comm,add_eq_right,sub_eq_zero]
  unfold flag
  split <;> simp_all only [Prod.ext_iff,Sum.inl.injEq] <;> grind

lemma target (v : Room A J h r) :
    (Q.world P D hH v).role (loc v).2.1 = 1 :=
  ((Q.same_loc P D hH v v).mpr rfl).1

lemma world_clear (v : Room A J h r) (p : Port C (Label C B) n h r) (x)
    (hx : M.reach P D p x) (ha : (Q.world P D hH v).role (loc x).2.1 = 0) :
    (Q.raw P D (Q.world P D hH v) x ≠ (D.target p.2.2.1).pair ((Q.world P D hH v).pick p)
      ∨ p.2.2.1.2 ≠ none) ∧
    (p.2.2.1.2 ≠ none → (Q.world P D hH v).pick p = false) := by
  let w := start M v
  let k := fun p => (Q.clear P D hH w p).choose
  have he := Q.raw_fixed P D hH w k x ha
  exact he.symm ▸ (Q.clear P D hH w p).choose_spec x hx ha

end MapTo
end CriticalSets.Rail
