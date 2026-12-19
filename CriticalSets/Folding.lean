import CriticalSets.Occupy
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

open Finset
variable [Fintype J]
def Rect (J : Type) (h r N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Z : Boxes (Cell r) J h V),
    Fintype.card V = N ∧ ∀ v j, Count (Z.hit v j) 2

lemma volume_two (d h r : ℕ) (hd : 2 ≤ d) (hh : 2 ≤ h) :
    4 ∣ volume d h r := by
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow 2 (show 2 ≤ h from hh)).trans (dvd_pow_self _ (by omega : d ≠ 0))

lemma rect_start (j : J) (hh : 0 < h) : Rect J h r (volume (Fintype.card J) h r / 2) := by
  let e : Word h ≃ Bool × Word (h-1) := Fintype.equivOfCardEq (by
    rw [word_count,card_prod,card_bool,word_count,← pow_succ',Nat.sub_add_cancel hh])
  let V := Cell r × Word (h-1) × ({k : J // k ≠ j} → Word h)
  let hit := fun (v : V) (k : J) (x : Word h) =>
    if hk : k = j then (e x).2 = v.2.1 else x = v.2.2 ⟨k,hk⟩
  let home := fun (v : V) (k : J) =>
    if hk : k = j then e.symm (false,v.2.1) else v.2.2 ⟨k,hk⟩
  have hi (v : V) (k : J) : hit v k (home v k) := by
    by_cases hk : k = j <;> simp [hit,home,hk]
  have hf (c : Cell r) (l : Address J h) : ∃ v : V, v.1 = c ∧ ∀ k, hit v k (l k) := by
    refine ⟨(c,(e (l j)).2,fun k => l k.val),rfl,?_⟩
    intro k; by_cases hk : k = j <;> simp [hit,hk]
  have hu (x y : V) (he : x.1 = y.1) (l : Address J h)
      (hx : ∀ k, hit x k (l k)) (hy : ∀ k, hit y k (l k)) : x = y := by
    refine Prod.ext he (Prod.ext ?_ ?_)
    · exact Eq.trans (Eq.symm (show (e (l j)).2 = _ by simpa [hit] using hx j))
        (by simpa [hit] using hy j)
    funext k
    exact Eq.trans (Eq.symm (show l k.val = _ by simpa [hit,k.property] using hx k.val))
      (by simpa [hit,k.property] using hy k.val)
  refine ⟨V,inferInstance,⟨Prod.fst,home,hit,hi,hf,hu⟩,?_,?_⟩
  · have hc : Fintype.card {k : J // k ≠ j} = Fintype.card J - 1 := by
      rw [card_subtype_compl (fun k => k = j),card_subtype_eq]
    have hj : 0 < Fintype.card J := card_pos_iff.mpr ⟨j⟩
    have eq : 2 * Fintype.card V = volume (Fintype.card J) h r := by
      unfold V volume
      rw [card_prod,card_prod,word_count,card_fun,word_count,hc]
      have hz : (2:ℕ)^h = 2*2^(h-1) := by rw [← pow_succ',Nat.sub_add_cancel hh]
      conv_rhs => rhs; rw [← Nat.sub_add_cancel hj,pow_succ]
      rw [show Fintype.card (Cell r) = r+1 from Fintype.card_fin _]
      rw [hz]
      ring
    omega
  intro v k
  change Count (hit v k) _
  by_cases hk : k = j
  · refine ((Count.all Bool).map (fun b => e.symm (b,v.2.1)) (t:=hit v k) ?_).weaken card_bool.le
    intro x hx
    have he : (e x).2 = v.2.1 := by simpa [hit,hk] using hx
    exact ⟨(e x).1,trivial,by rw [← he]; exact e.symm_apply_apply x⟩
  refine (Count.unique (p:=hit v k) ?_).weaken (by decide)
  intro x y hx hy; simp only [hit,dite_eq_right hk] at hx hy; exact hx.trans hy.symm

lemma rect_all (j : J) (hh : 0 < h) (N : ℕ) (hl : volume (Fintype.card J) h r / 2 ≤ N)
    (hu : N ≤ volume (Fintype.card J) h r) : Rect J h r N := by
  induction N,hl using Nat.le_induction with
  | base => exact rect_start j hh
  | succ N _ ih =>
    obtain ⟨V,hV,Z,hc,hz⟩ := ih (by omega)
    have h : Fintype.card V < Fintype.card (Cell r) * (2^h)^Fintype.card J := by
      rw [hc,show Fintype.card (Cell r) = r+1 from Fintype.card_fin _]
      exact hu
    obtain ⟨x,k,u,hx,hne⟩ := Z.large h
    refine ⟨Option V,inferInstance,Z.split x k u hx hne,by rw [card_option,hc],?_⟩
    exact fun y i => (hz (y.getD x) i).sub (fun _ h => h.1)

variable {V : Type}
lemma boxCap (Z : Boxes (Cell r) J h V) (k : Cell r) (j : J) (x : Word h) :
    Count (fun v => Z.loc v = k ∧ Z.hit v j x) ((2^h)^(Fintype.card J-1)) := by
  let f := fun v => Function.update (Z.home v) j x
  have hf (v) (hv : Z.hit v j x) (a) : Z.hit v a (f v a) := by
    by_cases he : a = j
    · simp [f,he,hv]
    simp [f,he,Z.inside]
  have hw : Count (fun w : Address J h => w j = x) ((2^h)^(Fintype.card J-1)) := by
    refine ⟨univ.filter (fun w : Address J h => w j = x),?_,by simp⟩
    rw [Finset.card_filter,slice_card]
  refine hw.pull f (by intros; simp [f]) ?_
  intro v y a b he
  exact Z.unique v y (a.1.trans b.1.symm) (f v) (hf _ a.2) (he.symm ▸ hf _ b.2)

def boxTile (Z : Boxes (Cell r) J h V) (hf : ∀ v j, Count (Z.hit v j) 2) :
    Tiles J V h r (some true = (none : Option Bool)) (some true = some false) where
  layer := Z.loc
  home := Z.home
  hit := Z.hit
  inside := Z.inside
  full k _ l := (Z.full k l).imp fun _ h => ⟨h.1,fun j => Or.inl (h.2 j)⟩
  narrow := by simp
  unique := by simp
  single := by simp
  apart _ _ h e := Z.apart h e
  few := hf
  cap := boxCap Z

def lineTile (j : J) : Tiles J (Word h) h r (none = (none : Option Bool)) (none = some false) where
  layer _ := 0
  home v _ := v
  hit v _ x := v = x
  inside _ _ := rfl
  full _ h _ := ⟨fun _ => false,(h rfl).symm,fun _ => Or.inr rfl⟩
  narrow _ x := ⟨x,rfl,fun _ => rfl⟩
  unique _ _ _ _ _ h g := h.trans g.symm
  single _ _ _ _ h := h
  apart _ _ _ h := ⟨j,h.symm⟩
  few _ _ := (Count.unique (fun _ _ h k => h.symm.trans k)).weaken (by decide)
  cap _ _ _ := (Count.unique (fun _ _ h k => h.2.trans k.2.symm)).weaken (Nat.one_le_pow _ _ (by positivity))

def gridTile (J : Type) [Fintype J] (h r : ℕ) :
    Tiles J (Cell r × Address J h) h r (some false = (none : Option Bool)) (some false = some false) where
  layer := Prod.fst
  home := Prod.snd
  hit v j x := v.2 j = x
  inside _ _ := rfl
  full k _ l := ⟨(k,l),rfl,fun _ => Or.inl rfl⟩
  narrow := by simp
  unique := by simp
  single _ _ _ _ h := h
  apart x y he hn := by by_contra! h; exact hn (Prod.ext he (funext h).symm)
  few _ _ := (Count.unique (fun _ _ h k => h.symm.trans k)).weaken (by decide)
  cap k j x := by
    have hw : Count (fun w : Address J h => w j = x) ((2^h)^(Fintype.card J-1)) := by
      refine ⟨univ.filter (fun w : Address J h => w j = x),?_,by simp⟩
      rw [Finset.card_filter,slice_card]
    exact hw.map (Prod.mk k) (by rintro ⟨a,b⟩ ⟨ha,hb⟩; exact ⟨_,hb,Prod.ext ha.symm rfl⟩)
end CriticalSets.Rail
