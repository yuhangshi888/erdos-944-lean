import CriticalSets.Parameters

/-! Interpolation and concatenation with parity in Section 10. -/
namespace CriticalSets.Regular

lemma intervals (l r : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, l (i+1) ≤ r i)
    (t : ℕ) (hl : l 0 ≤ t) (hr : t ≤ r k) :
    ∃ i ≤ k, l i ≤ t ∧ t ≤ r i := by
  induction k with
  | zero => exact ⟨0,le_rfl,hl,hr⟩
  | succ k ih =>
    by_cases e : l (k+1) ≤ t
    · exact ⟨k+1,le_rfl,e,hr⟩
    · obtain ⟨i,hi,ht⟩ := ih (fun j hj => h _ (by omega)) (by have := h k (by omega); omega)
      exact ⟨i,by omega,ht⟩

/-- Once a cell fills its parity class from M through 2M, any admissible
larger order is attained by finitely many such cells. -/
theorem concatenate (D M n : ℕ) (hM : 0 < M) (hm : Even (M*D)) (hn : M ≤ n)
    (he : Even (n*D)) (cell : ℕ → Prop)
    (h : ∀ x, M ≤ x → x ≤ 2*M → Even (x*D) → cell x) :
    ∃ sizes : List ℕ, sizes ≠ [] ∧ sizes.sum = n ∧ ∀ x ∈ sizes, cell x ∧ Even (x*D) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 2*M
    · refine ⟨[n],by simp,by simp,?_⟩
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨h _ hn hs he,he⟩
    · have hp : Even ((n-M)*D) := by
        rw [Nat.sub_mul,Nat.even_sub (Nat.mul_le_mul_right _ hn)]
        exact iff_of_true he hm
      obtain ⟨s,_,hsum,hc⟩ := ih (n-M) (by omega) (by omega) hp
      refine ⟨M::s,by simp,by rw [List.sum_cons,hsum]; omega,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨h _ le_rfl (by omega) hm,hm⟩
      · exact hc _ hx
end CriticalSets.Regular
