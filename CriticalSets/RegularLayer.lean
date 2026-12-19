import CriticalSets.Parameters

/-! Zero-based indices. No powers of two or restrictions on the layer count. -/
namespace CriticalSets.Regular
namespace Layer
variable {C : Type*}

def step (u v z b a : C) : Prop :=
  ∃ x y w, (x = z ∨ x = u) ∧ (y = u ∨ y = v) ∧ (w = v ∨ w = z) ∧
    b ≠ x ∧ x ≠ y ∧ y ≠ w ∧ w ≠ a

lemma force {u v z a : C} (h : step u v z z a) (ha : a = u ∨ a = z) :
    a = u := by
  obtain ⟨x,y,w,hx,hy,hw,h1,h2,h3,h4⟩ := h
  obtain rfl := hx.resolve_left h1.symm
  obtain rfl := hy.resolve_left h2.symm
  obtain rfl := hw.resolve_left h3.symm
  exact ha.resolve_right h4.symm

theorem collision (u v z : C) (U V : ℕ → C) (n : ℕ)
    (h0 : U 0 = u) (hn : V n = v)
    (hu : ∀ j ≤ n, U j = u ∨ U j = z) (hv : ∀ j ≤ n, V j = v ∨ V j = z)
    (hp : ∀ j < n, step u v z (V j) (U (j+1))) :
    ∃ j ≤ n, U j = u ∧ V j = v := by
  by_contra! h
  have hall : ∀ j ≤ n, U j = u := by
    intro j hj
    induction j with
    | zero => exact h0
    | succ j ih =>
      have he := (hv j (by omega)).resolve_left (h j (by omega) (ih (by omega)))
      have hs := hp j (by omega)
      rw [he] at hs
      exact force hs (hu _ hj)
  exact h n le_rfl (hall n le_rfl) hn

theorem route (u v z : C) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (n a : ℕ) (ha : a ≤ n) :
    ∃ U V : ℕ → C, U 0 = u ∧ V n = v ∧
      (∀ j, U j = u ∨ U j = z) ∧ (∀ j, V j = v ∨ V j = z) ∧
      (∀ j < n, step u v z (V j) (U (j+1))) ∧
      ∀ j, (U j = u ∧ V j = v) ↔ j = a := by
  refine ⟨fun j => if j ≤ a then u else z,fun j => if a ≤ j then v else z,
    by simp,by simp [ha],?_,?_,?_,?_⟩
  · intro j; dsimp only; split <;> simp
  · intro j; dsimp only; split <;> simp
  · intro j _
    dsimp only
    by_cases h : j < a
    · rw [ite_eq_right (by omega : ¬a ≤ j),ite_eq_left (by omega : j+1 ≤ a)]
      exact ⟨u,v,z,Or.inr rfl,Or.inr rfl,Or.inr rfl,huz.symm,huv,hvz,huz.symm⟩
    · rw [ite_eq_left (by omega : a ≤ j),ite_eq_right (by omega : ¬j+1 ≤ a)]
      exact ⟨z,u,v,Or.inl rfl,Or.inl rfl,Or.inl rfl,hvz,huz.symm,huv,hvz⟩
  · intro j
    dsimp only
    split_ifs <;> simp [huz.symm,hvz.symm] <;> omega

/-- A flag string records the common values on consecutive cell interfaces. -/
theorem flag_unique (n : ℕ) (f : ℕ → ℕ) (h : Monotone f) (h0 : f 0 = 0)
    (hn : f n = 1) : ∃! i, i < n ∧ f i = 0 ∧ f (i+1) = 1 := by
  have hex : ∃ j, f j = 1 := ⟨n,hn⟩
  let j := Nat.find hex
  have hj : f j = 1 := Nat.find_spec hex
  have hle : j ≤ n := Nat.find_min' hex hn
  have hp : 0 < j := by by_contra! he; rw [show j = 0 by omega,h0] at hj; omega
  have hz : f (j-1) = 0 := by
    have hle' := h (Nat.sub_le j 1)
    have hne := Nat.find_min hex (show j-1 < j by omega)
    change f (j-1) ≠ 1 at hne
    omega
  refine ⟨j-1,⟨by omega,hz,by rw [Nat.sub_add_cancel hp]; exact hj⟩,?_⟩
  rintro i ⟨_,hi,hi'⟩
  have hmin : j ≤ i+1 := Nat.find_min' hex hi'
  by_contra hne
  have he := h (show j ≤ i by omega)
  omega
end Layer
end CriticalSets.Regular
