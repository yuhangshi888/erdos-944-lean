import CriticalSets.CoordinatesR
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

variable (P : Palette C J) (D : Chart C U B) (L : Link C X B)

def mask (x : C) := Palette.twin x (P.spare x x) (P.left _ _).symm
def omit2 (x y : C) := mask P (P.spare x y)

lemma omit2_left (x y : C) : x ≠ omit2 P x y false := (P.left _ _).symm
lemma omit2_right (x y : C) : y ≠ omit2 P x y false := (P.right _ _).symm

def fresh (x y z : C) : C :=
  if h : ∃ a, a ≠ x ∧ a ≠ y ∧ a ≠ z then h.choose else x

lemma fresh_ok [Fintype C] (hq : 4 ≤ card C) (x y z : C) :
    fresh x y z ≠ x ∧ fresh x y z ≠ y ∧ fresh x y z ≠ z := by
  have h : ∃ a, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x,y,z} : Finset C).card < (Finset.univ : Finset C).card from by
        have := Finset.card_insert_le x ({y,z} : Finset C)
        have := Finset.card_insert_le y ({z} : Finset C)
        rw [Finset.card_singleton] at this
        rw [Finset.card_univ]; omega)
    exact ⟨a,by simpa using ha⟩
  rw [fresh,dite_eq_left h]
  exact h.choose_spec

def tag (pair : Bool ↪ C) (a : Option B → C) (i p : C) : Tag C B :=
  {Tag.basic P a i p with pair := pair}

def sample (i : Arm) (f : Arm → Flag U → Bool → Option B → C) (u : U) :=
  omit2 P (f i (.inl u) false none) (f i (.inl u) true none)

structure Ink (C U B : Type) where
  i : Arm
  f : Arm → Flag U → Bool → Option B → C
  fixed : ∀ a, i ≠ a → ∀ v w b d t, f a v b t = f a w d t

namespace Ink
variable (I : Ink C U B)
def apply (w : Row C U J n h r) (p : Post U J n h R) :=
  I.f w.a (w.atCell p.1) (digit w.toInput p)
    (if w.role I.i = 1 then D.plan (w.atCell p.1) else none)
def plain (u : U) :=
  tag P (sample P I.i I.f u) (I.f (I.i-1) (.inr false) false)
    (I.f (I.i-2) (.inr false) false none) (I.f (I.i-3) (.inr false) false none)

lemma fixedAt (w : Row C U J n h r) (p : Post U J n h R)
    {i : Arm} (hi : w.role I.i = i) (hn : i ≠ 0) :
    I.apply D w p = I.f (I.i-i) (.inr false) false
      (if i = 1 then D.plan (w.atCell p.1) else none) := by
  have he : I.i-i = w.a := by rw [← hi,Row.role,sub_sub_cancel]
  rw [apply,hi,he]
  exact I.fixed w.a (sub_ne_zero.mp (show w.role I.i ≠ 0 by rw [hi]; exact hn)) _ _ _ _ _

lemma obey (w : Row C U J n h r) (p : Post U J n h R) :
    w.follows D p.1 I.i (I.plain P p.2.2.1) (I.apply D w p) := by
  refine ⟨fun ht => ?_,fun hi => ?_,fun hp => ?_⟩
  · rw [I.fixedAt D w p ht (by decide),ite_eq_left rfl]; rfl
  · rw [I.fixedAt D w p hi (by decide),ite_eq_right (show (2:Arm) ≠ 1 by decide)]; rfl
  · rw [I.fixedAt D w p hp (by decide),ite_eq_right (show (3:Arm) ≠ 1 by decide)]
    exact (P.left _ _).symm

lemma miss (w : Row C U J n h r) (p : Post U J n h R)
    (ha : w.role I.i = 0) :
    ∃ d, ∀ q : Post U J n h R, q.1 = p.1 → q.2.2 = p.2.2 →
      I.apply D w q ≠ sample P I.i I.f p.2.2.1 d := by
  have fixed : ∀ q : Post U J n h R, I.apply D w q = I.f I.i (w.atCell q.1) (digit w.toInput q) none := by
    intro q
    rw [apply,ha,ite_eq_right (show (0:Arm) ≠ 1 by decide)]
    rw [show I.i = w.a from sub_eq_zero.mp ha]
  by_cases hx : w.atCell p.1 = .inl p.2.2.1
  · refine ⟨false,?_⟩
    intro q eq _
    rw [fixed,eq,hx]
    cases digit w.toInput q
    · exact omit2_left P _ _
    · exact omit2_right P _ _
  obtain ⟨d,hd⟩ := Palette.avoid (sample P I.i I.f p.2.2.1) (I.apply D w p)
  refine ⟨d,?_⟩
  intro q eq eu
  change ¬ flag w.c p.1 w.u = .inl p.2.2.1 at hx
  rw [fixed] at hd ⊢
  simp only [digit,eq,eu,hx,ite_false] at hd ⊢
  exact hd.symm
end Ink
end CriticalSets.Rail
