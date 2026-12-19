import CriticalSets.Folding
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

abbrev Group (C B : Type) (n : ℕ) := Cell n × Arm × Tag C B

def price (d h r : ℕ) := 2^h + 62*volume d h r

lemma spread {V : Type} [Fintype V] {d h r N D : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h)
    (hn : N ≤ card V * price d h r) (hgap : card V * price d h r - N ≤ card V * (volume d h r / 2))
    (he : Even (N * D)) :
    ∃ m : V → ℕ, (∀ v, volume d h r/2 ≤ m v ∧ m v ≤ volume d h r ∧ Even (m v * D)) ∧
      (∑ v, (2^h + 61*volume d h r + m v)) = N := by
  let w := volume d h r
  have h₄ : 4 ∣ w := volume_two _ _ _ hd hh
  have h₂ : Even w := even_iff_two_dvd.mpr (dvd_trans (by decide) h₄)
  have hu : Even (price d h r) :=
    (even_two.pow_of_ne_zero (by omega : h ≠ 0)).add (h₂.mul_left _)
  let t := card V * price d h r - N
  have hv : Even (t*D) := by
    unfold t
    rw [Nat.sub_mul,Nat.even_sub (Nat.mul_le_mul_right _ hn)]
    exact iff_of_true ((hu.mul_left _).mul_right _) he
  have H : ∃ l : V → ℕ, (∀ v, l v ≤ w/2 ∧ Even (l v * D)) ∧ ∑ v, l v = t := by
    by_cases ed : Even D
    · obtain ⟨l,hl,ht⟩ := split_sum (fun _ : V => w/2) t (by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]; exact hgap)
      exact ⟨l,fun v => ⟨hl v,ed.mul_left _⟩,ht⟩
    have et := (Nat.even_mul.mp hv).resolve_right ed
    obtain ⟨z,hz⟩ := et
    have ht : z ≤ card V * (w/4) := by
      have hw : w/2 = w/4*2 := by omega
      change t ≤ card V * (w/2) at hgap
      rw [hw,← mul_assoc] at hgap; omega
    obtain ⟨l,hl,hs⟩ := split_sum (fun _ : V => w/4) z (by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]; exact ht)
    refine ⟨fun v => 2*l v,fun v => ⟨by change 2*l v ≤ w/2; have := hl v; omega,(even_two.mul_right _).mul_right _⟩,?_⟩
    rw [← Finset.mul_sum,hs,hz,two_mul]
  obtain ⟨l,hl,ht⟩ := H
  clear h₄
  refine ⟨fun v => w-l v,?_,?_⟩
  · intro v
    obtain ⟨hx,hp⟩ := hl v
    change w/2 ≤ w-l v ∧ w-l v ≤ w ∧ _
    refine ⟨by omega,Nat.sub_le _ _,?_⟩
    rw [Nat.sub_mul,Nat.even_sub (Nat.mul_le_mul_right _ (by omega : l v ≤ w))]
    exact iff_of_true (h₂.mul_right _) hp
  have hp (v) : l v ≤ w := (hl v).1.trans (Nat.div_le_self _ _)
  have eq (v) : 2^h + 61*volume d h r + (w-l v) = price d h r - l v := by
    rw [← Nat.add_sub_assoc (hp v)]
    congr 1; unfold price w; ring
  simp_rw [eq]
  rw [Finset.sum_tsub_distrib _ (fun v _ => show l v ≤ price d h r by
    apply (hp v).trans
    exact (Nat.le_mul_of_pos_left w (show 0 < 62 by decide)).trans (Nat.le_add_left _ _)),
    ht,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  unfold t; omega

lemma many_orders [Fintype B] {d D N : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h)
    (ht : 0 < card (Copies C B)) (he : Even (N*D))
    (hn : 126 * card (Copies C B) * (63*volume d h r) ≤ N) :
    ∃ n, ∃ m : Group C B n → ℕ,
      (∀ v, volume d h r/2 ≤ m v ∧ m v ≤ volume d h r ∧ Even (m v * D)) ∧
      (∑ v, (2^h + 61*volume d h r + m v)) = N := by
  let T := card (Copies C B)
  let w := volume d h r
  let b := T * price d h r
  have hb : 0 < b := by unfold b T price; positivity
  have hv : 2^h ≤ w := by
    exact (Nat.le_self_pow (by omega : d ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hu : b ≤ T * (63*w) := Nat.mul_le_mul_left _ (show 2^h + 62*w ≤ 63*w by omega)
  have hk : 126 ≤ N/b := (Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_le_mul_left _ hu).trans
    (by rw [← mul_assoc]; exact hn))
  let n := N/b
  have hc : card (Group C B n) = (n+1)*T := by
    rw [card_prod,show card (Cell n) = n+1 from card_fin _]
  refine ⟨n,?_⟩
  apply spread hd hh _ _ he
  · rw [hc,mul_assoc]
    change N ≤ (n+1)*b
    rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hb).le
  rw [hc,mul_assoc]
  have h₁ : (n+1)*b - N ≤ b := by rw [Nat.succ_mul]; have := Nat.div_mul_le_self N b; unfold n; omega
  apply h₁.trans
  apply hu.trans
  rw [mul_assoc,mul_left_comm (n+1)]
  apply Nat.mul_le_mul_left
  have hw : 4 ∣ w := volume_two d h r hd hh
  exact le_trans (show 63*w ≤ 126*(w/2) by omega)
    (Nat.mul_le_mul_right _ (by unfold n; omega))

structure Extra (J : Type) (h r : ℕ) where
  V : Type
  fin : Fintype V
  box : Boxes (Cell r) J h V
  few : ∀ v j, Count (box.hit v j) 2

namespace Extra
variable (L : Group C B n → Extra J h r)

def field (i : I C B n) : Type :=
  match i.2.2.2 with
  | none => Word h
  | some false => Cell r × Address J h
  | some true => (L (i.1,i.2.1,i.2.2.1)).V

instance (i : I C B n) : Fintype (field L i) := by
  rcases i with ⟨c,a,t,_|(_|_)⟩
  · exact inferInstanceAs (Fintype (Word h))
  · exact inferInstanceAs (Fintype (Cell r × Address J h))
  · exact (L (c,a,t)).fin

def tile (j : J) : ∀ i : I C B n,
    Tiles J (field L i) h r (i.2.2.2 = none) (i.2.2.2 = some false)
  | (_,_,_,none) => lineTile j
  | (_,_,_,some false) => gridTile J h r
  | (c,a,t,some true) => boxTile (L (c,a,t)).box (L (c,a,t)).few
def floor (j : J) : Floor (field L) J h r where
  tiles := tile L j
  line _ _ _ := Function.Embedding.refl _
  grid _ _ _ := Equiv.refl _
  gpos _ _ _ _ := ⟨rfl,rfl⟩

omit [Fintype C] in
lemma sizeG (c a t) :
    card (field L (homeG c a t)) = volume (card J) h r := by
  change card (Cell r × Address J h) = _
  simp only [Cell,Address,Word,card_prod,card_fun,card_fin,card_bool,volume]

omit [Fintype C] in
lemma sizeS (c a t) : card (field L (homeS c a t)) = 2^h := word_count h
omit [Fintype C] in
lemma sizeE (c a t) :
    card (field L (c,a,t,some true)) = @Fintype.card _ (L (c,a,t)).fin := rfl

lemma area [Fintype B] (m : Group C B n → ℕ)
    (hm : ∀ v, @Fintype.card _ (L v).fin = m v) :
    card (Room (field L) J h r) = ∑ v : Group C B n, (2^h + 61*volume (card J) h r + m v) := by
  have ht (i : I C B n) : card (Tanks C B J n h r i) = 4*volume (card J) h r := by
    simp only [Tanks,Tank,Cell,Address,Word,card_prod,card_fun,card_bool,card_fin,volume]
  rw [card_sigma]
  simp only [Block,card_sum,card_prod,ht,card_fin,sum_prod_type,sum_option,sum_bool]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro t _
  rw [sizeE,hm,show card (field L (c,a,t,none)) = _ from sizeS L c a t,
    show card (field L (c,a,t,some false)) = _ from sizeG L c a t]
  ring
end Extra
end CriticalSets.Rail
