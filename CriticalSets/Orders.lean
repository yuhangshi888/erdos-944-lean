import CriticalSets.Interpolation

/-! The extremal function and the order theorem in integer form. -/

noncomputable section
namespace CriticalSets
open Fintype
open scoped Classical
set_option synthInstance.maxSize 1024

theorem triangle_lower_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ K N : ℕ, 0 < K ∧ ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, AttainsFree (d+1) n (r+1) ∧ n^(d-1) ≤ K*r^d := by
  let C := Fin (d+1)
  let J := Fin d
  have hc : card C = d+1 := card_fin _
  have hj : card J = d := card_fin _
  let P := Palette.make (C:=C) (J:=J) (by omega) (by omega)
  obtain ⟨z⟩ : Nonempty (Bool ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_bool]; omega)
  let L := Tests.link z (Cube.flexibleMesh (d:=d) (by omega))
  let X := Tests.Extras C
  let B := Tests.Test z × Cube.Point d
  let E := reserve d
  let T := card (Copies C B)
  let A := Network.shift C X B J E d
  have ht : 0 < T := by
    let t : Tag C B := (Profiles.defaultTag (E:=E) P).1
    exact card_pos_iff.mpr ⟨0,t⟩
  refine ⟨cost d T A,bottom d T E (side d A 1),?_,?_⟩
  · unfold cost scale
    positivity
  intro n hn
  obtain ⟨r,hr,hl,hu⟩ := interval hd ht hn
  have hs := Network.realization P L hd hj hc hr (le_refl A) hl hu
  refine ⟨copies d r ^ d - 1,?_,lower_power hd hr hu⟩
  rw [Nat.sub_add_cancel (pow_pos (a:=copies d r) (by unfold copies; positivity) d)]
  exact hs

theorem lower_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ K N : ℕ, 0 < K ∧ ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, Attains (d+1) n (r+1) ∧ n^(d-1) ≤ K*r^d := by
  obtain ⟨K,N,hK,h⟩ := triangle_lower_bound d hd
  refine ⟨K,N,hK,?_⟩
  intro n hn
  obtain ⟨r,hr,hl⟩ := h n hn
  exact ⟨r,hr.weaken,hl⟩

/-- The extremal function in the original parameters of the problem.
We insert zero even at orders admitting no k-vertex-critical graph. -/
def possible (k n : ℕ) := {r : ℕ | r = 0 ∨ Attains (k-1) n (r+1)}

def f (k n : ℕ) := sSup (possible k n)

theorem possible_bdd {k n : ℕ} (hk : 4 ≤ k) (hn : 0 < n) :
    ∀ r ∈ possible k n, r^(k-2) ≤ 4*(4*(k-1)+1)^(k-2)*n^(k-3) := by
  rintro r (rfl|⟨V,_,hv,G,hg⟩)
  · rw [zero_pow (by omega : k-2 ≠ 0)]
    exact Nat.zero_le _
  have : Nonempty V := card_pos_iff.mp (by omega)
  have hu := upper_bound (by omega : 2 ≤ k-1) hg
  rw [hv,Nat.sub_sub,Nat.sub_sub] at hu
  exact le_trans (Nat.pow_le_pow_left (Nat.le_succ r) _) hu

theorem isGreatest {k n : ℕ} (hk : 4 ≤ k) (hn : 0 < n) :
    IsGreatest (possible k n) (f k n) := by
  have h : BddAbove (possible k n) := by
    refine ⟨4*(4*(k-1)+1)^(k-2)*n^(k-3),fun r hr => ?_⟩
    exact (Nat.le_self_pow (by omega : k-2 ≠ 0) r).trans (possible_bdd hk hn r hr)
  exact ⟨Nat.sSup_mem ⟨0,Or.inl rfl⟩ h,fun _ hr => le_csSup h hr⟩

/-- The order theorem, free of real powers. Every order n at least N
is covered, with no congruence or subsequence restrictions. -/
theorem order_of_growth (k : ℕ) (hk : 4 ≤ k) :
    ∃ K N : ℕ, 0 < K ∧ ∀ n : ℕ, N ≤ n →
      Attains (k-1) n (f k n+1) ∧
      n^(k-3) ≤ K*(f k n)^(k-2) ∧
      (f k n)^(k-2) ≤ 4*(4*(k-1)+1)^(k-2)*n^(k-3) := by
  obtain ⟨K,N,hk',h⟩ := lower_bound (k-2) (by omega)
  refine ⟨K,N+1,hk',fun n hn => ?_⟩
  have hp : 0 < n := by omega
  obtain ⟨r,hr,hb⟩ := h n (by omega)
  rw [show k-2+1 = k-1 by omega] at hr
  rw [Nat.sub_sub] at hb
  have hm := isGreatest hk hp
  have hrf : r ≤ f k n := hm.2 (show r ∈ possible k n from Or.inr hr)
  have hc : n^(k-3) ≤ K*(f k n)^(k-2) :=
    hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrf _))
  refine ⟨?_,hc,possible_bdd hk hp _ hm.1⟩
  rcases hm.1 with he|he
  · rw [he,zero_pow (by omega : k-2 ≠ 0),mul_zero] at hc
    exact ((pow_pos hp _).not_ge hc).elim
  · exact he

/-- The same order on the triangle-free subclass, with a triangle-free
witness at every sufficiently large order and an upper bound on the
unrestricted maximum. -/
theorem triangle_order (k : ℕ) (hk : 4 ≤ k) :
    ∃ K N : ℕ, 0 < K ∧ ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, AttainsFree (k-1) n (r+1) ∧
        n^(k-3) ≤ K*r^(k-2) ∧ r ≤ f k n ∧
        (f k n)^(k-2) ≤ 4*(4*(k-1)+1)^(k-2)*n^(k-3) := by
  obtain ⟨K,N,hk',h⟩ := triangle_lower_bound (k-2) (by omega)
  refine ⟨K,N+1,hk',?_⟩
  intro n hn
  have hp : 0 < n := by omega
  obtain ⟨r,hr,hb⟩ := h n (by omega)
  rw [show k-2+1 = k-1 by omega] at hr
  rw [Nat.sub_sub] at hb
  have hm := isGreatest hk hp
  exact ⟨r,hr,hb,hm.2 (show r ∈ possible k n from Or.inr hr.weaken),
    possible_bdd hk hp _ hm.1⟩

end CriticalSets
