import CriticalSets.Slices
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

variable [Fintype E] [Fintype F]
include hH

lemma sent (g a) :
    Count (Q.Go P D (Q.many g a)) (10*card E + 3*4*card F*(2*s) + (2^h)^(card J-1)) := by
  have hs := (gs_forw P D hH g).map Q.one
    (t:=fun y => ∃ x, H.gs D.toChart g x ∧ Q.one x = y) (fun _ h => h)
  have hg := ((gg_forw P D hH g).prod (Count.all (Fin (2*s)))).map
    (fun p => Q.many p.1 p.2) (t:=fun y => ∃ k t, H.gg D.toChart g k ∧ Q.many k t = y)
    (by rintro y ⟨k,t,h,rfl⟩; exact ⟨(k,t),⟨h,trivial⟩,rfl⟩)
  rw [card_fin] at hg
  have he := (Count.unique (p:=fun p => H.emit p = g)
    (fun _ _ h k => hH.eInj (h.trans k.symm))).bind (M.reach P D)
    (fun p _ => M.outgoing P D p)
    (t:=fun y => ∃ p, H.emit p = g ∧ M.reach P D p y) (fun _ h => h)
  rw [one_mul] at he
  apply ((hs.add hg).add he).sub
  intro y hy
  generalize eq : Q.many g a = x at hy
  cases hy with
  | gs k b z h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Q.put.injective eq))
    exact .inl (.inl ⟨_,h,rfl⟩)
  | gg k b l t h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Q.put.injective eq))
    exact .inl (.inr ⟨_,_,h,rfl⟩)
  | out p b _ h =>
    exact .inr ⟨p,(Prod.mk.inj (Sum.inr.inj (Q.put.injective eq))).1.symm,h⟩

lemma sent_any (v) :
    Count (Q.Go P D v) (10*card E + 3*4*card F*(2*s) + (2^h)^(card J-1)) := by
  by_cases hv : ∃ y, Q.Go P D v y
  · obtain ⟨y,h⟩ := hv
    obtain ⟨_,g,a,rfl⟩ := Go.src_core Q P D h
    exact Q.sent P D hH g a
  exact ⟨∅,Nat.zero_le _,fun x e => (hv ⟨x,e⟩).elim⟩

omit [Fintype E] in
lemma pins_in (hR : 0 < R) (v) :
    Count (fun y => ∃ g a x, Q.one x = v ∧ H.gs D.toChart g x ∧ Q.many g a = y)
      (10 * (R * (r+1) * card F) * (2*s)) := by
  have he := (Count.unique (p:=fun x => Q.one x = v) (fun _ _ h k =>
    Sum.inl.inj (Q.put.injective (h.trans k.symm)))).bind (fun x g => H.gs D.toChart g x)
    (fun x _ => gs_back P D hH hR x)
    (t:=fun g => ∃ x, Q.one x = v ∧ H.gs D.toChart g x) (fun _ h => h)
  have ht := he.prod (Count.all (Fin (2*s)))
  rw [one_mul,card_fin] at ht
  apply ht.map (fun p => Q.many p.1 p.2)
  rintro _ ⟨g,a,x,h,e,rfl⟩
  exact ⟨(g,a),⟨⟨x,h,e⟩,trivial⟩,rfl⟩

variable [Fintype B] [∀ i, Fintype (A i)]

lemma ceiling (hR : 0 < R) (x : Room A J h r) :
    (Q.old P D hH).degree x ≤
    10*card E + 3*4*card F*(2*s) + (2^h)^(card J-1) +
      10 * (R * (r+1) * card F) * (2*s) + card C * 2 * (2*s) := by
  have hi := (M.incoming P D x).prod (Count.all (Fin (2*s)))
  rw [card_fin] at hi
  have out := hi.map (fun p => Q.many (H.emit p.1) p.2)
    (t:=fun y => ∃ p a, M.reach P D p x ∧ Q.many (H.emit p) a = y)
    (by rintro y ⟨p,a,h,rfl⟩; exact ⟨(p,a),⟨h,trivial⟩,rfl⟩)
  obtain ⟨u,hu,he⟩ := (((Q.sent_any P D hH x).add (Q.pins_in P D hH hR x)).add out)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card ?_).trans hu
  intro y hy
  apply he
  rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with e|e
  · exact .inl (.inl e)
  cases e with
  | gs g a z h => exact .inl (.inr ⟨g,a,z,rfl,h,rfl⟩)
  | gg g a k t e => exact .inl (.inl (.gg _ _ _ _ (gg_flip D e)))
  | out p a _ hp => exact .inr ⟨p,a,hp,rfl⟩
end MapTo

def cap (q d e f R h r s : ℕ) :=
    10*e + 3*4*f*(2*s) + (2^h)^(d-1) + 10 * (R * (r+1) * f) * (2*s) + q * 2 * (2*s)
def volume (d h r : ℕ) := (r+1)*(2^h)^d

def Result (q s degree n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
    G.IsRegularOfDegree degree ∧ G.CliqueFree 3 ∧ Regular.Exact G q s

namespace MapTo
variable (Q : MapTo M H s)
  (P : CriticalSets.Palette C J) (D : Plan C B) (hH : H.Sound D.toChart P)
  [Fintype E] [Fintype F] [Fintype G] [Fintype B] [∀ i, Fintype (A i)]
include hH Q

theorem finish {d q degree N : ℕ} (hj : card J = d) (hc : card C = q)
    (hd : 2 ≤ d) (hh : 0 < h) (hs : 0 < s) (hR : 0 < R)
    (hcap : cap q d (card E) (card F) R h r s ≤ degree)
    (hw : card (Batch C E F h) * degree ≤ volume d h r)
    (ha : ∀ i, card (A i) ≤ volume d h r ∧ Even (card (A i) * degree))
    (hn : card (Room A J h r) = N) (t : Tag C B) : Result q s degree N := by
  let v := Q.many (H.emit (0,0,D.grid t,0,t.z,
    fun _ => false)) (half (⟨0,hs⟩ : Fin s))
  have hv : inGrid (loc v).2.2 := by unfold v; rw [Q.loc_g]; exact ⟨rfl,rfl⟩
  let _ : Nonempty (Room A J h r) := ⟨v⟩
  let e : C ≃ Fin q := Fintype.equivFinOfCardEq hc
  have hd' : 0 < degree := by
    have hp : 0 < (2^h)^(d-1) := by positivity
    unfold cap at hcap; omega
  have hq : 2*(q*(2*s)) ≤ degree := by
    rw [show 2*(q*(2*s)) = q*2*(2*s) by ring]
    unfold cap at hcap; omega
  have ht : ∀ i, card (Tanks C B J n h r i) = 4*volume d h r := by
    intro i
    simp only [Tanks,Tank,Cell,Address,card_prod,card_fin,card_fun,Word,card_bool,hj,volume]
  have hnon : 0 < card (Batch C E F h) := card_pos_iff.mpr ⟨none⟩
  have hvol := (Nat.le_mul_of_pos_left degree hnon).trans hw
  have hdeg (i) (x : A i) : (Q.old P D hH).degree (core i x) ≤ degree := by
    apply (Q.ceiling P D hH hR _).trans
    rw [hc,hj]
    exact hcap
  let deficit := degree-q*(2*s)
  have hr : Ready (Q.old P D hH) Q.classOf degree deficit := by
    refine ⟨hd',by unfold deficit; omega,?_,?_,?_,?_,hdeg,?_,?_⟩
    · intro i; rw [ht]; unfold deficit; omega
    · intro i; rw [ht]; have := (ha i).1; omega
    · intro i; rw [ht]; exact (Even.mul_right (show Even 4 from ⟨2,rfl⟩) _).mul_right _
    · intro i
      rw [Finset.sum_tsub_distrib _ (fun x _ => hdeg i x),Finset.sum_const,Finset.card_univ,smul_eq_mul]
      exact (Nat.even_sub (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hdeg i x) |>.trans
        (by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]))).mpr
          (iff_of_true (ha i).2 (Q.even_core P D hH hh (by omega) i))
    · intro i j y; rw [Q.pool_degree P D hH,hc]; unfold deficit; omega
    · intro i a b he; exact Q.block P D hH he rfl
  obtain ⟨T,_,hreg,htri,hq'⟩ := complete_certificate hr (Q.triangle P D hH) (Q.apart P D hH)
    hs (Q.force P D hH q e.symm) (Q.holes P D hH q e) (Q.marks P D v)
    (Q.marks_adj P D hH v) (Q.marks_card P D v) (Q.palette P D hH q e v _
      (fun b x y ho h he => ho (Q.mark_ok P D hH v hv b x y h he)))
  exact ⟨_,inferInstance,T,hn,hreg,htri,hq'⟩

end MapTo
end CriticalSets.Rail
