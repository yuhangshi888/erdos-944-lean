import CriticalSets.Circuit
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}


def bottom (hR : 0 < R) (b : Bank h R) : Node h :=
  ⟨b.1,(Fintype.equivFinOfCardEq (word_count b.1.val)).symm ⟨b.2.val * R,by
    have ht := (Nat.le_div_iff_mul_le hR).mp (Nat.le_of_lt_succ b.2.isLt)
    have : 0 < 2^b.1.val := by positivity
    omega⟩⟩

lemma compress_bottom (hR : 0 < R) (b : Bank h R) : compress R (bottom hR b) = b := by
  rcases b with ⟨i,x⟩
  simp [bottom,compress]
  apply Fin.ext
  exact (congrArg (fun z : Fin (2^i.val) => z.val/R)
    ((Fintype.equivFinOfCardEq (word_count i.val)).apply_symm_apply
      ⟨x.val * R,by
        have ht := (Nat.le_div_iff_mul_le hR).mp (Nat.le_of_lt_succ x.isLt)
        have : 0 < 2^i.val := by positivity
        omega⟩)).trans (Nat.mul_div_cancel _ hR)

lemma along {p t : Post U J n h R} (e : near p t) :
    localTo p.1 t.1 p.2.1 t.2.1 := by
  rcases e with ⟨e,h|⟨h,g⟩|⟨f,g,k⟩⟩|e
  · left; rw [h]; exact ⟨e,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · left; have := congrArg Fin.val h
    refine ⟨e,?_,?_⟩ <;> unfold short <;> omega
  · left; refine ⟨e,?_,?_⟩ <;> unfold short <;> omega
  · exact .inr e

def move (p t : Post U J n h R) : Fin 4 :=
  if p.1 ≠ t.1 then 3 else if p.2.1 = t.2.1 then 0
  else if p.2.1.1 = t.2.1.1 then 1 else 2

lemma bank_ext {a b : Bank h R} (ha : a.1.val = b.1.val) (hb : a.2.val = b.2.val) :
    a = b := by
  rcases a with ⟨i,x⟩; rcases b with ⟨j,y⟩
  obtain rfl : i = j := Fin.ext ha
  rw [show x = y from Fin.ext hb]

lemma move_spec {p t : Post U J n h R} (e : near p t) :
    (t.1,t.2.1.1.val,t.2.1.2.val) =
    if move p t = 3 then (advance p.1,p.2.1.1.val,p.2.1.2.val)
    else if move p t = 0 then (p.1,p.2.1.1.val,p.2.1.2.val)
    else if move p t = 1 then (p.1,p.2.1.1.val,p.2.1.2.val+1)
    else (p.1,p.2.1.1.val+1,0) := by
  rcases e with ⟨e,h|⟨h,g⟩|⟨f,g,k⟩⟩|⟨a,h⟩
  · simp [move,e,h]; rw [h]
  · have hn : p.2.1 ≠ t.2.1 := by intro he; rw [he] at g; omega
    simp [move,e,hn,h,g]
  · have hn : p.2.1.1 ≠ t.2.1.1 := by intro he; rw [he] at k; omega
    have hm : p.2.1 ≠ t.2.1 := fun e => hn (congrArg Sigma.fst e)
    simp [move,e,hn,hm,k,g]
  · by_cases he : p.1 = t.1
    · simp [move,he,h]; rw [h]
    simp [move,he,h,a]; rw [h]

structure W (C U J : Type) (n h R : ℕ) where
  p : Post U J n h R
  t : Post U J n h R
  e : Cable C U
  x : Key C U
  joint : Joint p t e.val.2 x

abbrev WInfo (C U J : Type) := (U × J) × Fin 4 × (U × J) × Cable C U × Key C U

def W.info (w : W C U J n h R) : WInfo C U J :=
  (w.p.2.2,move w.p w.t,w.t.2.2,w.e,w.x)

lemma W.same {w z : W C U J n h R} (hc : w.p.1 = z.p.1) (hb : w.p.2.1 = z.p.2.1)
    (hi : w.info = z.info) : w = z := by
  obtain ⟨hp,he⟩ := Prod.mk.inj hi
  have h : w.p = z.p := Prod.ext hc (Prod.ext hb hp)
  obtain ⟨hm,he⟩ := Prod.mk.inj he
  obtain ⟨ht,he⟩ := Prod.mk.inj he
  have hw := move_spec w.joint.1
  rw [hm,h,← move_spec z.joint.1] at hw
  have ht' : w.t = z.t := Prod.ext (Prod.mk.inj hw).1 (Prod.ext
    (bank_ext (Prod.mk.inj (Prod.mk.inj hw).2).1 (Prod.mk.inj (Prod.mk.inj hw).2).2) ht)
  cases w; cases z; simp only [Prod.mk.injEq] at he h ht'; grind

abbrev SId (C U J X : Type) (n h R : ℕ) :=
  (Post U J n h R × Key C U) ⊕ (W C U J n h R × X)
abbrev GId (C U J B : Type) (n h R r : ℕ) :=
  (W C U J n h R × B) ⊕ (Cell n × Arm × U × Cell r × Place C h)
abbrev SInfo (C U J X : Type) := ((U × J) × Key C U) ⊕ (WInfo C U J × X)
abbrev GInfo (C U J B : Type) := (WInfo C U J × B) ⊕ (Arm × U × ((C × Option Bool) ⊕ Pos))

def sp : SId C U J X n h R → Post U J n h R
  | .inl (p,_) => p
  | .inr (w,_) => w.p
def sf : SId C U J X n h R → SInfo C U J X
  | .inl (p,x) => .inl (p.2.2,x)
  | .inr (w,y) => .inr (w.info,y)
def gc : GId C U J B n h R r → Cell n
  | .inl (w,_) => w.p.1
  | .inr (c,_) => c
def gl : GId C U J B n h R r → Cell r
  | .inl _ => 0
  | .inr (_,_,_,j,_) => j
def gx (hR : 0 < R) : GId C U J B n h R r → Node h
  | .inl (w,_) => bottom hR w.p.2.1
  | .inr (_,_,_,_,y) => index y
def gf : GId C U J B n h R r → GInfo C U J B
  | .inl (w,b) => .inl (w.info,b)
  | .inr (_,i,u,_,y) => .inr (i,u,kind y)

lemma sInj : Function.Injective (fun x : SId C U J X n h R => ((sp x).1,(sp x).2.1,sf x)) := by
  rintro (⟨p,x⟩|⟨w,y⟩) (⟨t,z⟩|⟨v,k⟩) he <;> simp [sp,sf] at he ⊢
  · exact ⟨Prod.ext he.1 (Prod.ext he.2.1 he.2.2.1),he.2.2.2⟩
  exact ⟨W.same he.1 he.2.1 he.2.2.1,he.2.2.2⟩

lemma gInj (hR : 0 < R) :
    Function.Injective (fun x : GId C U J B n h R r => (gc x,gl x,gx hR x,gf x)) := by
  rintro (⟨w,y⟩|⟨c,i,u,j,a⟩) (⟨v,k⟩|⟨d,f,t,g,b⟩) he <;>
    simp [gc,gl,gx,gf] at he ⊢
  · have hh := congrArg (compress R) he.2.1
    rw [compress_bottom,compress_bottom] at hh
    exact ⟨W.same he.1 hh he.2.2.1,he.2.2.2⟩
  exact ⟨he.1,he.2.2.2.1,he.2.2.2.2.1,he.2.1,identify he.2.2.2.2.2 he.2.2.1⟩

end CriticalSets.Rail
