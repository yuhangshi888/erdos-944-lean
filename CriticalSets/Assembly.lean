import CriticalSets.Growth
import CriticalSets.Realize

/-! The finite construction at one scale, with a whole interval of
allowable orders. All cardinalities refer to physical vertices. -/

noncomputable section
namespace CriticalSets
open Fintype
open scoped Classical
set_option synthInstance.maxSize 1024

/-- A witness includes the exact order. The threshold s means at most
s-1 edges can be removed. -/
def Attains (q n s : ℕ) :=
  ∃ (V : Type) (_ : Fintype V), card V = n ∧ ∃ G : SimpleGraph V, Qualifies G q s

/-- The same witness can be required to contain no triangle. -/
def AttainsFree (q n s : ℕ) :=
  ∃ (V : Type) (_ : Fintype V), card V = n ∧ ∃ G : SimpleGraph V,
    Qualifies G q s ∧ G.CliqueFree 3

theorem AttainsFree.weaken {q n s : ℕ} (h : AttainsFree q n s) : Attains q n s := by
  obtain ⟨V,hV,he,G,hg,_⟩ := h
  exact ⟨V,hV,he,G,hg⟩

def side (d A r : ℕ) := 2^(d*(r+A))
def copies (d r : ℕ) := 2^((d-1)*r)
def bottom (d T E L : ℕ) := T * (L + L^d + E)
def top (d T E L : ℕ) := T * (L + L^d + E * L^d)

lemma room {d A r K : ℕ} (hd : 2 ≤ d) (hK : K ≤ A) :
    K * (copies d r * 2^(r+A)) ≤ side d A r := by
  have hk : K ≤ 2^A := hK.trans Nat.lt_two_pow_self.le
  apply le_trans (Nat.mul_le_mul_right _ hk)
  rw [copies,side,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he : (d-1)*r+r = d*r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [mul_add]
  have hl := Nat.mul_le_mul_right A hd
  omega

namespace Network
variable (C X B J : Type) [Fintype C] [Fintype X] [Fintype B] [Fintype J]

/-- All dependence on the finite palettes and gadgets is absorbed
into a single fixed additive shift before exponentiating. -/
def shift (E d : ℕ) : ℕ :=
  (factor C B J E d + 2 * factor C B J E d ^ 2 * card X) +
  (4 * factor C B J E d ^ 2 * card B + 12 * card (Forest C B E) * d)

variable {C X B J} [Nonempty C] (P : Palette C J) (L : Link C X B)

include P L in
lemma realization {d E r A n : ℕ} (hd : 2 ≤ d) (hj : card J = d)
    (hc : card C = d+1) (hr : 0 < r) (ha : shift C X B J E d ≤ A)
    (hl : bottom d (card (Copies C B)) E (side d A r) ≤ n)
    (hu : n ≤ top d (card (Copies C B)) E (side d A r)) :
    AttainsFree (d+1) n ((copies d r)^d) := by
  let h := d*(r+A)
  let M := copies d r
  let T := card (Copies C B)
  have hm : 0 < M := by unfold M copies; positivity
  have hh : 0 < h := by unfold h; positivity
  have hs : card (Single C X B J E h) ≤ 2^h := by
    have hk := room (r:=r) hd ((Nat.le_add_right _ _).trans ha)
    refine le_trans (count_single C X B J E d (r+A)) (le_trans ?_ hk)
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hm)
  have hg : (∑ b : Batch C B J E h, span d M b) ≤ 2^h :=
    (total C B J E d (r+A) M (by omega)).trans (room hd ((Nat.le_add_left _ _).trans ha))
  obtain ⟨s⟩ : Nonempty (Single C X B J E h ↪ Word h) :=
    Function.Embedding.nonempty_of_card_le (by rw [word_count]; exact hs)
  obtain ⟨g,hg'⟩ := pack_copies (m:=M^d) P.j₀ batch (span d M) hg
    (fun t => by rw [hj]; exact capacity d M (by omega) t)
  let base := T * (2^h+(2^h)^d)
  have h₁ : base + card (Aux C B E) ≤ n := by
    rw [card_prod,card_fin]
    unfold base T
    rw [←mul_add]
    exact hl
  have h₂ : n ≤ base + card (Aux C B E) * (2^h)^card J := by
    rw [card_prod,card_fin,hj]
    unfold base T
    rw [mul_assoc (card (Copies C B)) E,←mul_add]
    exact hu
  obtain ⟨Y,_,hy,⟨Z⟩⟩ := Boxes.every (Aux C B E) J h (n-base) (by omega) (by omega)
  let V := Ground C B J Y h
  have hv : card V = n := by
    rw [Geometry.order,hj,hy]
    change base + (n-base) = n
    omega
  have : Nonempty V := by
    let t : Tag C B := (Profiles.defaultTag (E:=E) P).1
    exact ⟨.inl ((0,t),fun _ => false)⟩
  let D := design P L E h
  have H : D.Valid P := valid P L (by omega) E hh
  let R := Geometry.place Z P D s g hg'
  let e : Fin (d+1) ≃ C := Fintype.equivOfCardEq (by rw [card_fin,hc])
  exact ⟨V,inferInstance,hv,R.graph H,R.qualifies H e (pow_pos hm _), R.triangle_free H⟩

end Network
end CriticalSets
