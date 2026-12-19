import CriticalSets.Statement
import CriticalSets.RegularRobust
import CriticalSets.RegularNecessary
import CriticalSets.RegularOrders
import CriticalSets.RegularLayer
import CriticalSets.Orders
import CriticalSets.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Critical edge sets in vertex-critical graphs

For every fixed k ≥ 4 the extremal edge-deletion tolerance fₖ(n) has
order n^((k-3)/(k-2)), for all sufficiently large n.

* `Qualifies G q s` is the graph predicate, with q = k - 1 and s = r + 1.
* `Attains q n s` quantifies over simple graphs on exactly n vertices.
* `possible k n` inserts zero, then `f k n` takes the supremum.
* `isGreatest` proves that the supremum really is a maximum for k ≥ 4,
  n ≥ 1, even before the agreement of the upper and lower bounds.
* `order_of_growth` gives the stronger integer version with the upper
  constant and an actual witness for every sufficiently large n.
* `triangle_main` proves that the same order is attainable even in triangle-free graphs.
* `main` gives the usual two-sided real-power statement.
* `minimum_degree` gives the necessary bound q · s ≤ δ(G).
* `Regular.theorem_1_2` proves the complete prescribed-degree theorem, with
  exact edge threshold defined by a minimum over finite edge subsets.
* `Regular.sufficient` proves the existence direction with the predicate Exact.
* `degree_bound` gives the four-colour obstruction s ≤ 72 · 8^⌊6n/D⌋
  for any positive lower bound D on the minimum degree.
-/

namespace CriticalSets

private lemma root {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ((x:ℝ)^d)^((d:ℝ)⁻¹) = x := by
  have h : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [←Real.rpow_natCast_mul (by positivity),mul_inv_cancel₀ h.ne',Real.rpow_one]

private lemma take_roots {a b c d e i : ℕ} (hd : 0 < d) (he : 0 < e)
    (h₁ : a^i ≤ e*b^d) (h₂ : b^d ≤ c*a^i) :
    ((e:ℝ)^((d:ℝ)⁻¹))⁻¹ * (a:ℝ)^((i:ℝ)/d) ≤ b ∧
    (b:ℝ) ≤ (c:ℝ)^((d:ℝ)⁻¹) * (a:ℝ)^((i:ℝ)/d) := by
  have r₁ : (a:ℝ)^i ≤ (e:ℝ)*(b:ℝ)^d := by exact_mod_cast h₁
  have r₂ : (b:ℝ)^d ≤ (c:ℝ)*(a:ℝ)^i := by exact_mod_cast h₂
  have lt := Real.rpow_le_rpow (by positivity) r₁ (by positivity : 0 ≤ (d:ℝ)⁻¹)
  have gt := Real.rpow_le_rpow (by positivity) r₂ (by positivity : 0 ≤ (d:ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) (by positivity),root hd] at lt gt
  rw [inv_mul_le_iff₀ (by positivity),div_eq_mul_inv,Real.rpow_natCast_mul (by positivity)]
  exact ⟨lt,gt⟩

/-- For fixed k ≥ 4, the maximum r such that there is an n-vertex
k-vertex-critical graph retaining chromatic number k after deletion
of any set of at most r edges is Θₖ(n^((k-3)/(k-2))). -/
theorem main (k : ℕ) (hk : 4 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (n:ℝ)^(((k:ℝ)-3)/((k:ℝ)-2)) ≤ f k n ∧
      (f k n:ℝ) ≤ C * (n:ℝ)^(((k:ℝ)-3)/((k:ℝ)-2)) := by
  obtain ⟨K,N,hK,h⟩ := order_of_growth k hk
  let U := 4*(4*(k-1)+1)^(k-2)
  let t := ((↑(k-2:ℕ):ℝ))⁻¹
  refine ⟨((K:ℝ)^t)⁻¹,(U:ℝ)^t,by positivity,by unfold U; positivity,N,?_⟩
  intro n hn
  obtain ⟨_,hl,hu⟩ := h n hn
  have hp := take_roots (by omega : 0 < k-2) hK hl hu
  rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at hp
  norm_num only [Nat.cast_ofNat] at hp
  unfold t
  rw [Nat.cast_sub (by omega : 2 ≤ k)]
  norm_num only [Nat.cast_ofNat]
  exact hp

/-- The optimal exponent is still attained if triangles are forbidden.
Here the upper bound holds even without that restriction. -/
theorem triangle_main (k : ℕ) (hk : 4 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, AttainsFree (k-1) n (r+1) ∧
        c * (n:ℝ)^(((k:ℝ)-3)/((k:ℝ)-2)) ≤ r ∧ r ≤ f k n ∧
        (f k n:ℝ) ≤ C * (n:ℝ)^(((k:ℝ)-3)/((k:ℝ)-2)) := by
  obtain ⟨K,N,hK,h⟩ := triangle_order k hk
  obtain ⟨_,C,_,hC,N',h'⟩ := main k hk
  let t := ((↑(k-2:ℕ):ℝ))⁻¹
  refine ⟨((K:ℝ)^t)⁻¹,C,by positivity,hC,max N N',?_⟩
  intro n hn
  obtain ⟨r,hr,hl,hu,ht⟩ := h n (le_trans (le_max_left ..) hn)
  refine ⟨r,hr,?_,hu,(h' n (le_trans (le_max_right ..) hn)).2⟩
  have hp := (take_roots (by omega : 0 < k-2) hK hl
    ((Nat.pow_le_pow_left hu (k-2)).trans ht)).1
  rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at hp
  norm_num only [Nat.cast_ofNat] at hp
  unfold t
  rw [Nat.cast_sub (by omega : 2 ≤ k)]
  norm_num only [Nat.cast_ofNat]
  exact hp

end CriticalSets
