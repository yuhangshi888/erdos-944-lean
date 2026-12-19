import CriticalSets.Parameters

/-! Realize an arbitrary left margin and a balanced right margin.
The proof minimizes the total positive discrepancy. -/
namespace CriticalSets.Regular
open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def load (A : X → Finset Y) (y : Y) : ℕ :=
  ∑ x, if y ∈ A x then 1 else 0

lemma load_sum (A : X → Finset Y) : ∑ y, load A y = ∑ x, (A x).card := by
  unfold load
  rw [sum_comm]
  simp

private lemma opposite {l c : Y → ℕ} (hs : ∑ y, l y = ∑ y, c y)
    {a : Y} (ha : c a < l a) : ∃ b, l b < c b := by
  by_contra! h
  exact (ne_of_lt (sum_lt_sum (fun y _ => h y) ⟨a,mem_univ _,ha⟩)) hs.symm

theorem realize (r : X → ℕ) (c : Y → ℕ)
    (hr : ∀ x, r x ≤ Fintype.card Y) (hc : ∀ a b, c a ≤ c b + 1)
    (hs : ∑ x, r x = ∑ y, c y) :
    ∃ A : X → Finset Y, (∀ x, (A x).card = r x) ∧ ∀ y, load A y = c y := by
  let S := univ.filter (fun A : X → Finset Y => ∀ x, (A x).card = r x)
  have hex : S.Nonempty := by
    have h : ∀ x, ∃ t : Finset Y, t.card = r x := by
      intro x
      obtain ⟨t,_,ht⟩ := exists_subset_card_eq (show r x ≤ #(univ : Finset Y) by simpa using hr x)
      exact ⟨t,ht⟩
    choose A hA using h
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image S (fun B => ∑ y, (load B y - c y)) hex
  have ha := (mem_filter.mp hA).2
  have ht : ∑ y, load A y = ∑ y, c y := by rw [load_sum]; simp_rw [ha]; exact hs
  suffices hu : ∀ a, load A a ≤ c a by
    refine ⟨A,ha,fun y => (hu y).antisymm ?_⟩
    by_contra! h
    obtain ⟨b,hb⟩ := opposite ht.symm h
    exact (hu b).not_gt hb
  intro a
  by_contra! h1
  obtain ⟨b,h2⟩ := opposite ht h1
  have hn : a ≠ b := by rintro rfl; omega
  have hl : load A b < load A a := by have := hc b a; omega
  have hx : ∃ x, a ∈ A x ∧ b ∉ A x := by
    by_contra! h
    apply hl.not_ge
    unfold load
    apply sum_le_sum
    intro x _
    by_cases e : a ∈ A x
    · simp [e,h x e]
    · simp [e]
  obtain ⟨x,hx,hb⟩ := hx
  let T := insert b ((A x).erase a)
  let B := fun z => if z = x then T else A z
  have hm : B ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
    by_cases hz : z = x
    · subst z
      have e : b ∉ (A x).erase a := fun m => hb (mem_of_mem_erase m)
      simp only [B, ite_true,T,card_insert_of_notMem e,card_erase_add_one hx,ha]
    · simp [B,hz,ha]
  have step (y : Y) : load B y + (if y ∈ A x then 1 else 0) =
      load A y + (if y ∈ T then 1 else 0) := by
    unfold load
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase univ (fun u => if y ∈ A u then 1 else 0) (mem_univ x)]
    have e : ∑ u ∈ univ.erase x, (if y ∈ B u then 1 else 0) =
        ∑ u ∈ univ.erase x, (if y ∈ A u then 1 else 0) := by
      exact sum_congr rfl (fun u hu => by simp [B,(mem_erase.mp hu).1])
    rw [e,show B x = T by simp [B]]
    omega
  apply (hmin B hm).not_gt
  have drop : load B a - c a < load A a - c a := by
    have h := step a
    simp [T,hx,hn] at h
    omega
  refine sum_lt_sum ?_ ⟨a,mem_univ _,drop⟩
  intro y _
  by_cases h : y = a
  · subst y; exact drop.le
  have e := step y
  by_cases h' : y = b
  · subst y; simp [T,hb] at e; omega
  · simp [T,h',h] at e
    omega

theorem balanced (Y : Type*) [Fintype Y] [Nonempty Y] (t H : ℕ)
    (ht : t ≤ Fintype.card Y * H) :
    ∃ c : Y → ℕ, (∑ y, c y) = t ∧ (∀ y, c y ≤ H) ∧ ∀ a b, c a ≤ c b + 1 := by
  let n := Fintype.card Y
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show t % n ≤ #(univ : Finset Y) by
    rw [card_univ]; exact (Nat.mod_lt _ hn).le)
  let c : Y → ℕ := fun y => t / n + if y ∈ S then 1 else 0
  have hb : ∀ a b, c a ≤ c b + 1 := by intro a b; unfold c; split_ifs <;> omega
  have hc : ∑ y, c y = t := by
    simpa [c,sum_add_distrib,hs,n] using Nat.div_add_mod t n
  refine ⟨c,hc,?_,hb⟩
  intro a
  by_contra! h
  have hl := sum_lt_sum (s := univ) (f := fun _ : Y => H) (g := c)
    (fun y _ => by have := hb a y; omega) ⟨a,mem_univ _,h⟩
  rw [hc,sum_const,card_univ,smul_eq_mul] at hl
  omega
end CriticalSets.Regular
