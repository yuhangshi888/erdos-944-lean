import CriticalSets.Five
import CriticalSets.Assembly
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

lemma bank_card (hR : 0 < R) :
    card (Bank h R) ≤ h+1 + 4*2^h/R := by
  have ht : ∑ k : Cell h, (2^k.val-1)/R ≤ 4*2^h/R := by
    rw [Nat.le_div_iff_mul_le hR,Finset.sum_mul]
    refine (Finset.sum_le_sum (g:=fun k : Cell h => 2^(k.val+1)) ?_).trans (series h)
    intro k _
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [card_sigma]
  simp only [Width,card_fin,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Cell,smul_eq_mul,mul_one] at *
  omega

lemma seats_s [Fintype E] (hR : 0 < R) (hr : 8 * card E ≤ R)
    (hh : 8 * (card E + 1) ≤ h) : Nonempty ((Bank h R × E) ↪ Word h) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [card_prod,word_count]
  have h₁ : (h+1)*card E*2 ≤ 2^h := by
    have ht : (h+1)*card E*4 ≤ h^2 := by
      nlinarith only [Nat.mul_le_mul (show h+1 ≤ 2*h by omega) (show 8*card E ≤ h by omega)]
    have he := square_growth h
    omega
  have h₂ : (4*2^h/R)*card E*2 ≤ 2^h := by
    have h₁ := Nat.mul_le_mul_left (4*2^h/R) hr
    have h₂ := Nat.div_mul_le_self (4*2^h) R
    nlinarith only [h₁,h₂]
  apply (Nat.mul_le_mul_right _ (bank_card hR)).trans
  rw [add_mul]; omega

def bx (x : Node h × F) := (x.2,x.1.1)

lemma bx_bound [Fintype F] (t : F × Cell h) :
    card {x : Node h × F // bx x = t} ≤ 2^t.2.val := by
  let f : {x : Node h × F // bx x = t} → Word t.2.val :=
    fun p => p.property ▸ (show Word (bx p.val).2.val from p.val.1.2)
  let e : Node h × F → Σ u : F × Cell h, Word u.2.val := fun x => ⟨bx x,x.1.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩ h
    obtain ⟨eq,h⟩ := Sigma.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [show x = y from eq_of_heq h]
  have hf (x : {x : Node h × F // bx x = t}) : e x.val = ⟨t,f x⟩ := by
    rcases x with ⟨x,hx⟩; subst t; rfl
  rw [← word_count]
  exact card_le_of_injective f (fun x y h => Subtype.ext (he (by rw [hf,hf,h])))

lemma seats_g [Fintype F] {d a b : ℕ} (j : J) (hd : 2 ≤ d) (hj : card J = d)
    (ha : card F * (4*d) ≤ a) (hm : 2*s ≤ (copies d b)^d) :
    ∃ g : ((Node (d*(b+a)) × F) × Fin (2*s)) ↪ Address J (d*(b+a)),
      ∀ x y j, g x j = g y j → bx x.1 = bx y.1 := by
  let u := copies d b
  apply pack_copies j bx (fun t => u * 2^(t.2.val/d+1))
  · rw [sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum]
    apply le_trans _ (room (r:=b) hd ha)
    have he := levels d (b+a) (by omega)
    unfold u
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans_eq (by ring)
  intro t
  rw [hj,mul_pow,←pow_mul,mul_comm]
  refine Nat.mul_le_mul hm ((bx_bound t).trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  have hdiv := Nat.mod_add_div t.2.val d
  have hmod := Nat.mod_lt t.2.val (by omega : 0 < d)
  rw [Nat.mul_comm d (t.2.val / d)] at hdiv
  omega

namespace MapTo
variable (M : Floor A J h r) (H : Circuit C (Label C B) B J S G E F n h R r)
  (D : Plan C B) (P : CriticalSets.Palette C J)
  (hH : H.Sound D.toChart P) (ez : (Bank h R × E) ↪ Word h)
  (fz : ((Node h × F) × Fin (2*s)) ↪ Address J h)
  (hf : ∀ x y j, fz x j = fz y j → bx x.1 = bx y.1)

def posS (x : S) := M.line (H.sc x) (H.si x) (H.st x) (ez (H.sb x,H.sf x))
def posG (g : G) (a : Fin (2*s)) := M.grid (H.gc g) (H.gi g) (H.gt g)
  (H.gl g,fz ((H.gx g,H.gf g),a))
def assign : Id S G s → Room A J h r
  | .inl x => core _ (posS M H ez x)
  | .inr (g,a) => core _ (posG M H fz g a)

def inverseS (i : I C B n) (x : A i) : Option (Word h) :=
  match i,x with
  | (c,a,t,none),x => Function.extend (M.line c a t) some (fun _ => none) x
  | _,_ => none

def inverseG (i : I C B n) (x : A i) : Option (Cell r × Address J h) :=
  match i,x with
  | (c,a,t,some false),x => some ((M.grid c a t).symm x)
  | _,_ => none

include hH in
lemma assign_inj : Function.Injective (assign M H ez fz) := by
  let ds := fun v : Room A J h r => Sum.elim (inverseS M v.1) (fun _ => none) v.2
  let dg := fun v : Room A J h r => Sum.elim (inverseG M v.1) (fun _ => none) v.2
  have es (x) : ds (assign M H ez fz (.inl x)) = some (ez (H.sb x,H.sf x)) :=
    (M.line (H.sc x) (H.si x) (H.st x)).injective.extend_apply some (fun _ => none) (ez (H.sb x,H.sf x))
  have eg (g a) : dg (assign M H ez fz (.inr (g,a))) =
      some (H.gl g,fz ((H.gx g,H.gf g),a)) := by
    simp [dg,assign,core,inverseG,posG,homeG]
    exact (M.grid _ _ _).symm_apply_apply _
  rintro (x|⟨g,a⟩) (y|⟨k,b⟩) he
  · have ht := congrArg ds he
    rw [es,es] at ht
    exact congrArg Sum.inl (hH.sInj (Prod.ext (congrArg (fun v => v.1.1) he)
      (ez.injective (Option.some.inj ht))))
  · have ht : some (ez (H.sb x,H.sf x)) = none := (es x).symm.trans (congrArg ds he)
    contradiction
  · have ht : some (ez (H.sb y,H.sf y)) = none := (es y).symm.trans (congrArg ds he.symm)
    contradiction
  have ht := congrArg dg he
  rw [eg,eg] at ht
  obtain ⟨hl,ef⟩ := Prod.mk.inj (Option.some.inj ht)
  obtain ⟨hi,hb⟩ := Prod.mk.inj (fz.injective ef)
  exact congrArg Sum.inr (Prod.ext (hH.gInj (Prod.ext (congrArg (fun v => v.1.1) he)
    (Prod.ext hl hi))) hb)

def build : MapTo M H s where
  put := ⟨assign M H ez fz, assign_inj M H D P hH ez fz⟩
  place := by rintro (_|_); all_goals rfl
  isCore := by rintro (_|_); all_goals rfl
  slices := by
    have he (g a j x) (h : M.hit (assign M H ez fz (.inr (g,a))) j x) :
        fz ((H.gx g,H.gf g),a) j = x := by
      have hh := (M.tiles (homeG (H.gc g) (H.gi g) (H.gt g))).single (.inr rfl)
        (posG M H fz g a) j x h
      unfold posG at hh
      rw [(M.gpos _ _ _ _).2] at hh; exact hh
    intro g k a b j x _ h₁ h₂
    obtain ⟨hg,hx⟩ := Prod.mk.inj (hf _ _ j ((he g a j x h₁).trans (he k b j x h₂).symm))
    exact Prod.ext hg (congrArg (rank (id : C → C)) hx)

end MapTo
end CriticalSets.Rail
