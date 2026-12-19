import CriticalSets.Bounds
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

namespace Floor
variable (M : Floor A J h r) (P : CriticalSets.Palette C J) (D : Plan C B)
omit [Fintype C] in
lemma outgoing (p : Port C (Label C B) n h r) :
    Count (M.reach P D p) ((2^h)^(card J-1)) := by
  let j := axis P (D.target p.2.2.1) p.2.2.2.2.1
  let x := p.2.2.2.2.2
  let l := p.2.2.2.1
  by_cases hv : ∃ v, M.reach P D p v
  swap
  · exact ⟨∅,Nat.zero_le _,fun y e => (hv ⟨y,e⟩).elim⟩
  obtain ⟨v,hv⟩ := hv
  have eq (y) (hy : M.reach P D p y) : y.1 = v.1 ∧ loc y = loc v := by
    have he := hy.1.trans hv.1.symm
    exact ⟨congrArg (fun i => (i.1,i.2.1,i.2.2.1)) he,he⟩
  rcases v with ⟨i,v|⟨k,d,t,e⟩⟩
  · apply ((M.tiles i).cap l j x).map (core i)
    rintro ⟨a,y|y⟩ hy <;> obtain ⟨hh,he⟩ := eq _ hy <;> cases hh
    · exact ⟨y,hy.2,rfl⟩
    simp [loc] at he
  have hw : Count (fun w : Address J h => w j = x) ((2^h)^(card J-1)) := by
    refine ⟨Finset.univ.filter (fun w : Address J h => w j = x),?_,by simp⟩
    rw [Finset.card_filter,slice_card]
  apply hw.map (fun w => pool i k (d,l,w))
  rintro ⟨a,y|⟨k',d',t',e'⟩⟩ hy <;> obtain ⟨hh,he⟩ := eq _ hy <;> cases hh <;>
    simp [loc] at he
  obtain ⟨rfl,rfl⟩ := he
  have ht : t' = l := hy.2.1
  exact ⟨e',hy.2.2,by rw [ht]; rfl⟩

omit [Fintype C] in
lemma hit_count (v : Room A J h r) (j : J) : Count (M.hit v j) 2 := by
  rcases v with ⟨i,x|y⟩
  · exact (M.tiles i).few _ _
  exact (Count.unique (fun _ _ a b => Eq.trans (Eq.symm a) b)).weaken (by decide)

lemma incoming (v : Room A J h r) :
    Count (fun p => M.reach P D p v) (card C * 2) := by
  let j := fun c => axis P (D.target (loc v).2.2) c
  refine (Count.all C).bind
    (fun c p => ∃ x, M.hit v (j c) x ∧ dest (loc v) (M.layer v) c x = p)
    (fun c _ => (M.hit_count v (j c)).map _ (fun _ h => h)) ?_
  intro p hp
  refine ⟨p.2.2.2.2.1,trivial,p.2.2.2.2.2,?_,?_⟩
  · unfold j; rw [hp.1]; exact hp.2.2
  rw [hp.1,hp.2.1,dest_src]

end Floor

namespace MapTo
variable (Q : MapTo M H s)
  (P : CriticalSets.Palette C J) (D : Plan C B) (hH : H.Sound D.toChart P)
  [Fintype B] [∀ i, Fintype (A i)]
include hH

lemma pool_degree (i j y) : (Q.old P D hH).degree (pool i j y) = card C * (2*s) := by
  let x : Room A J h r := pool i j y
  let port := fun c => dest (loc x) (M.layer x) c
    (M.home x (axis P (D.target (loc x).2.2) c))
  let f := fun p : C × Fin (2*s) => Q.many (H.emit (port p.1)) p.2
  have hi : Function.Injective f := by
    intro a b e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inr.inj (Q.put.injective e))
    exact Prod.ext (congrArg (fun p => p.2.2.2.2.1) (hH.eInj h₁)) h₂
  have he : (Q.old P D hH).neighborFinset x = Finset.univ.image f := by
    ext z
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨p,a,rfl,hp⟩ := Q.only_pool P D hH h
      have ht : M.home x (axis P (D.target p.2.2.1) p.2.2.2.2.1) = p.2.2.2.2.2 := hp.2.2
      have hh : port p.2.2.2.2.1 = p := by
        unfold port
        rw [show loc x = src p from hp.1,show M.layer x = p.2.2.2.1 from hp.2.1]
        exact (congrArg (dest (src p) p.2.2.2.1 p.2.2.2.2.1) ht).trans (dest_src p)
      exact ⟨(p.2.2.2.2.1,a),Finset.mem_univ _,by simp [f,hh]⟩
    rintro ⟨⟨c,a⟩,_,rfl⟩
    exact Or.inr (.out (port c) a x ⟨(src_dest _ _ _ _).symm,rfl,M.inside x _⟩
      (fun e => (Option.some_ne_none _ e.2).elim))
  change (Q.old P D hH).degree x = _
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,Finset.card_image_of_injective _ hi,
    Finset.card_univ,card_prod,card_fin]

variable [Fintype E] [Fintype F]
omit [Fintype J] [Fintype B] [Fintype F] in
lemma gs_forw (g) : Count (H.gs D.toChart g) (10 * card E) :=
  ((localF (H.gc g) (compress R (H.gx g))).prod (Count.all E)).pull
    (fun x => ((H.sc x,H.sb x),H.sf x)) (fun _ h => ⟨h.2.1,trivial⟩)
    (fun _ _ _ _ h => hH.sInj (congrArg (fun p => (p.1.1,p.1.2,p.2)) h))

omit [Fintype J] [Fintype B] [Fintype E] in
lemma gg_forw (g) : Count (H.gg D.toChart g) (3 * 4 * card F) :=
  (((near_count (H.gl g).val).prod (close_count (H.gx g))).prod (Count.all F)).pull
    (fun k => (((H.gl k).val,H.gx k),H.gf k)) (fun _ h => ⟨⟨h.2.2.1,h.2.2.2.1⟩,trivial⟩)
    (fun _ _ a b h => hH.gInj (Prod.ext (a.2.1.symm.trans b.2.1)
      (Prod.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj h).1).1)
        (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2))))

omit [Fintype J] [Fintype B] [Fintype E] in
lemma gs_back (hR : 0 < R) (x) :
    Count (fun g => H.gs D.toChart g x) (10 * (R * (r+1) * card F)) := by
  refine (localB (H.sc x) (H.sb x)).bind
    (fun p g => H.gc g = p.1 ∧ compress R (H.gx g) = p.2)
    (fun p _ => ?_) (fun g e => ⟨(H.gc g,compress R (H.gx g)),e.2.1,rfl,rfl⟩)
  have hc : Count (fun _ : Cell r => True) (r+1) := by simpa using Count.all (Fin (r+1))
  exact (((fiber hR p.2).prod hc).prod (Count.all F)).pull
    (fun g => ((H.gx g,H.gl g),H.gf g)) (fun _ h => ⟨⟨h.2,trivial⟩,trivial⟩)
    (fun g k a b h => hH.gInj (Prod.ext (a.1.trans b.1.symm)
      (congrArg (fun z => (z.1.2,z.1.1,z.2)) h)))

end MapTo
end CriticalSets.Rail
