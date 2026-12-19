import CriticalSets.OrdersR
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

variable [Fintype J] [Fintype C] [Fintype X] [Fintype B]
  {d a b N D : ℕ}

def slots (d e f a : ℕ) : Prop := 8*(e+1) ≤ a ∧ f*(4*d) ≤ a
def heads (d h : ℕ) := if d = 2 then h+1 else 1
def width (e f : ℕ) := e + f + 1

structure Fits (d e f t s D N : ℕ) : Prop where
  params : ∃ a b r, slots d e f a ∧ 2*s ≤ (copies d b)^d ∧
    cap (d+1) d e f (8*(e+1)) (d*(b+a)) r s ≤ D ∧
    width e f * heads d (d*(b+a)) * D ≤ volume d (d*(b+a)) r ∧
    126*t*(63*volume d (d*(b+a)) r) ≤ N

lemma lots (j : J) (hd : 2 ≤ d) (hj : card J = d) (hh : 2 ≤ h)
    (ht : 0 < card (Copies C B)) (he : Even (N*D))
    (hn : 126*card (Copies C B)*(63*volume d h r) ≤ N) :
    ∃ n, ∃ L : Group C B n → Extra J h r,
      (∀ i, card (Extra.field L i) ≤ volume d h r ∧ Even (card (Extra.field L i) * D)) ∧
      card (Room (Extra.field L) J h r) = N := by
  obtain ⟨n,m,hm,hs⟩ := many_orders hd hh ht he hn
  have hh' : 0 < h := by omega
  have H (v) : ∃ Z : Extra J h r, @Fintype.card _ Z.fin = m v := by
    obtain ⟨V,f,Z,hv,hz⟩ := rect_all j hh' (m v) (r:=r) (by rw [hj]; exact (hm v).1)
      (by rw [hj]; exact (hm v).2.1)
    exact ⟨⟨V,f,Z,hz⟩,hv⟩
  choose L hL using H
  refine ⟨n,L,?_,by rw [Extra.area L m hL,hj,hs]⟩
  rintro ⟨c,z,t,_|(_|_)⟩
  · rw [show card (Extra.field L (c,z,t,none)) = _ from Extra.sizeS L c z t]
    exact ⟨(Nat.le_self_pow (by omega : d ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)),(even_two.pow_of_ne_zero hh'.ne').mul_right _⟩
  · rw [show card (Extra.field L (c,z,t,some false)) = _ from Extra.sizeG L c z t,hj]
    have hdiv := volume_two d h r hd hh
    exact ⟨le_rfl,(even_iff_two_dvd.mpr (dvd_trans (by decide) hdiv)).mul_right _⟩
  rw [Extra.sizeE,hL]
  exact (hm _).2

lemma batch_bound {E F : Type} [Fintype E] [Fintype F] (hc : card C = d+1) :
    card (Batch C E F h) ≤ width (card E) (card F) * heads d h := by
  simp only [Batch,card_option,card_prod,card_sum,Cell,card_fin,bucket,width,heads,hc]
  by_cases e : d = 2
  · subst d; simp
  simp [e,show d+1 ≠ 3 by omega]

abbrev eType (C B J X : Type) := SInfo C (Label C B) J X
abbrev fType (C B J : Type) := GInfo C (Label C B) J B

theorem realize (P : Palette C J) (L : Link C X B) (t : Tag C B)
    (hd : 2 ≤ d) (hj : card J = d) (hc : card C = d+1)
    (hs : 0 < s) (he : Even (N*D))
    (hw : Fits d (card (eType C B J X)) (card (fType C B J)) (card (Copies C B)) s D N) :
    Result (d+1) s D N := by
  let E := eType C B J X
  let F := fType C B J
  let R := 8*(card E+1)
  obtain ⟨a,b,r,⟨ha,hf⟩,hm,hcap,hb,hn⟩ := hw.params
  let h := d*(b+a)
  have hR : 0 < R := by unfold R; omega
  have hL : R ≤ h := ha.trans ((Nat.le_add_left a b).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hh : 2 ≤ h := le_trans (show 2 ≤ R by unfold R; omega) hL
  have ht : 0 < card (Copies C B) := card_pos_iff.mpr ⟨0,t⟩
  obtain ⟨n,U,hu,hN⟩ := lots P.j₀ hd hj hh ht he (r:=r) hn
  let M := Extra.floor U P.j₀
  let Φ : Plan C B := Five.build P
  let Z := system P Φ.toChart L hR n h r
  have hz : Z.Sound Φ.toChart P := sound P Φ.toChart L hR (by omega) (Φ.grid t)
  let _ : Fintype (GId C (Label C B) J B n h R r) :=
    Fintype.ofInjective _ hz.gInj
  obtain ⟨ez⟩ := seats_s (E:=E) hR (by unfold R; omega) hL
  obtain ⟨fz,he⟩ := seats_g (F:=F) P.j₀ hd hj hf hm
  let Q := MapTo.build M Z Φ P hz ez fz he
  exact Q.finish P Φ hz hj hc hd (by omega) hs hR hcap
    ((Nat.mul_le_mul_right D (batch_bound hc)).trans hb) hu hN t

end CriticalSets.Rail
