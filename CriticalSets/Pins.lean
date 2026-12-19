import CriticalSets.Shade
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}
variable (P : Palette C J) (D : Chart C U B) (L : Link C X B) (hR : 0 < R)

abbrev WireS (C U J X : Type) (n h R : ℕ) := SId C U J X n h R
def output (R : ℕ) (p : Port C U n h r) : GId C U J B n h R r :=
  .inr (p.1,p.2.1,p.2.2.1,p.2.2.2.1,leaf p.2.2.2.2.1 p.2.2.2.2.2)

variable [Fintype C]
def system (n h r : ℕ) :
    Circuit C U B J (SId C U J X n h R) (GId C U J B n h R r)
      (SInfo C U J X) (GInfo C U J B) n h R r where
  sc x := (sp x).1
  sb x := (sp x).2.1
  sf := sf
  si x := (ink L x).i
  st x := (ink L x).plain P (sp x).2.2.1
  single := single D L
  gc := gc
  gl := gl
  gx := gx hR
  gf := gf
  gi := Sum.elim (fun p => p.1.e.val.1.1) (fun p => p.2.1)
  gt := Sum.elim (fun p => Cable.label P L p.1.e p.1.p.2.2.1 p.2)
    (fun p => treeTag P (D.target p.2.2.1) p.2.2.2.2)
  group w := Sum.elim (fun p => (Cable.main L p.1.e p.2).apply D w p.1.p)
    (fun p => tree P (D.target p.2.2.1) p.2.2.1 D w p.1 p.2.1 p.2.2.2.1 p.2.2.2.2)
  emit := output R

def req (i : Arm) (u : U) (j : Cell r) (y : Place C h) (z : C) : Key C U :=
  let T := D.target u
  let t := treeTag (B:=B) P T y
  (i,(),Sum.elim (fun s =>
    if permit P T u j y s.1 s.2 z then (ban P T u j y s.1 s.2).choose else z)
    (fun k => if k.val = 1 then t.z else if k.val = 2 then P.spare t.i t.i else t.p))
def station (R : ℕ) (c : Cell n) (u : U) (y : Place C h) : Post U J n h R :=
  (c,compress R (index y),u,useJ P (D.target u) y)

lemma near_self (c : Cell n) (b : Bank h R) : localTo c c b b :=
  .inl ⟨rfl,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

lemma gs_pin (c : Cell n) (i : Arm) (u : U) (j : Cell r) (y : Place C h) (z : C) :
    (system P D L hR n h r).gs D (.inr (c,i,u,j,y))
      (.inl (station P D R c u y,req P D i u j y z)) := by
  refine ⟨fun _ _ => rfl,near_self _ _,?_⟩
  intro w
  let t := treeTag (B:=B) P (D.target u) y
  let p := station P D R c u y
  let x := req P D i u j y z
  change tree P (D.target u) u D w c i j y ≠ read w.toInput p x ∧
    (w.moving c i (D.grid t) → read w.toInput p x = t.z)
  have hn (ha : w.role i ≠ 0) : read w.toInput p x =
      if w.role i = 1 then t.z else if w.role i = 2 then P.spare t.i t.i else t.p := by
    have hi : i ≠ w.a := sub_ne_zero.mp ha
    simp only [p,x,read,req,Ctrl.read,Ctrl.mode,dite_eq_right hi,Sum.elim_inr]
    rfl
  have ho := obey_tree P (D.target u) u D w c i j y
  refine ⟨?_,fun hm => by
    rw [hn (by rw [hm.1]; decide),ite_eq_left hm.1]⟩
  rcases arms (w.role i) with ha|ht|hi|hp
  · rw [tree,ite_eq_left ha]
    have he : i = w.a := sub_eq_zero.mp ha
    let d := digit w.toInput p
    have hd : w.atCell c = .inl u → d = pad w.l (index y).1 (useJ P (D.target u) y) := by
      intro e
      unfold d digit
      rw [ite_eq_left] <;> first | rfl | exact e
    have ok := permitted P (D.target u) u j w.layer y (w.atCell c) w.l d hd
    have hr : read w.toInput p x =
        if permit P (D.target u) u j y (w.atCell c) d z then
          (ban P (D.target u) u j y (w.atCell c) d).choose else z := by
      unfold read x req Ctrl.read
      simp only [Ctrl.mode,dite_eq_left he,Sum.elim_inl]
      rfl
    rw [hr]
    split
    · intro eq; rw [eq] at ok; exact (ban _ _ _ _ _ _ _).choose_spec ok
    · rename_i hz; intro eq; rw [eq] at ok; exact hz ok
  · rw [hn (by rw [ht]; decide),ite_eq_left ht,ho.1 ht]
    unfold t treeTag
    split <;> first | exact P.left _ _ | exact (P.left _ _).symm
  · rw [hn (by rw [hi]; decide),ite_eq_right (by rw [hi]; decide),ite_eq_left hi,ho.2.1 hi]
    exact (P.left _ _).symm
  · rw [hn (by rw [hp]; decide),ite_eq_right (by rw [hp]; decide),
      ite_eq_right (by rw [hp]; decide)]
    exact ho.2.2 hp

lemma gg_edge (c : Cell n) (i : Arm) (u : U) {j k : Cell r} {y z : Place C h}
    (he : edge (D.target u) j y k z) :
    (system P D L hR n h r).gg D (.inr (c,i,u,j,y)) (.inr (c,i,u,k,z)) := by
  have shape : short j.val k.val ∧ close (index y) (index z) := by
    unfold edge at he
    split at he
    · obtain ⟨rfl,rfl,hh⟩ := he
      refine ⟨⟨by omega,by omega⟩,?_⟩
      rcases hh with rfl|rfl
      · exact .inl rfl
      exact .inr ⟨_,.inr ⟨rfl,rfl⟩⟩
    · obtain ⟨_,rfl,rfl,rfl⟩ := he
      exact ⟨⟨by omega,by omega⟩,.inl rfl⟩
    · obtain ⟨_,eq,rfl,rfl⟩ := he
      exact ⟨⟨by omega,by omega⟩,.inl rfl⟩
    · subst_vars; exact ⟨⟨by omega,by omega⟩,.inl rfl⟩
    · subst_vars; exact ⟨⟨by omega,by omega⟩,.inl rfl⟩
    · contradiction
  refine ⟨rfl,rfl,shape.1,shape.2,fun w => ?_⟩
  obtain ⟨hn,hp⟩ := paired P _ u D w c i j he
  exact ⟨⟨hn,fun hm => (hp hm.1).1⟩,⟨hn.symm,fun hm => (hp hm.1).2⟩⟩

lemma wire_pin (w : W C U J n h R) (k : B) :
    (system P D L hR n h r).gs D (.inl (w,k)) (w.pin L k) := by
  refine ⟨(by intro p e; cases e),?_,?_⟩
  · change localTo w.p.1 _ (compress R (bottom hR w.p.2.1)) _
    rw [compress_bottom]; exact w.pin_near L k
  intro v
  change (Cable.main L w.e k).apply D v w.p ≠ single D L v (w.pin L k) ∧
    (v.moving w.p.1 w.e.val.1.1 (D.grid (Cable.label P L w.e w.p.2.2.1 k)) →
      single D L v (w.pin L k) = _)
  rw [W.pin_read]
  exact ⟨(Cable.sol L w.e v.a (v.atCell w.p.1) (digit v.toInput w.p)
    (Cable.instruction D w.e v w.p)).ok.2 k, Cable.baseEq P D L w.e v w.p k⟩

lemma wire_edge (w : W C U J n h R) (k y : B) (e : L.edge k y) :
    (system P D L hR n h r).gg D (.inl (w,k)) (.inl (w,y)) := by
  refine ⟨rfl,rfl,⟨le_rfl.trans (Nat.le_succ _),le_rfl.trans (Nat.le_succ _)⟩,.inl rfl,?_⟩
  intro v
  have hn := (Cable.sol L w.e v.a (v.atCell w.p.1) (digit v.toInput w.p)
    (Cable.instruction D w.e v w.p)).ok.1 k y e
  exact ⟨⟨hn,fun hm => w.free P D L v k y hm e⟩,
    ⟨hn.symm,fun hm => w.free P D L v y k hm (L.symm e)⟩⟩
end CriticalSets.Rail
