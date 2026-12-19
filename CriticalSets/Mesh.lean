import CriticalSets.Boundary

/-! A finite graph with a fixed colour map and an independent recolouring
that makes the neighbourhood of any requested vertex monochromatic. -/
noncomputable section
namespace CriticalSets

/-- The only geometric input needed in the finite construction. -/
structure Mesh (C W : Type*) where
  edge : W → W → Prop
  symm : ∀ {x y}, edge x y → edge y x
  full : ∀ p : W → C, (∀ x y, edge x y → p x ≠ p y) → Function.Surjective p
  peak : W → C
  proper : ∀ x y, edge x y → peak x ≠ peak y
  valley : W → W → C
  different : ∀ w x, valley w x ≠ peak x
  sound : ∀ w x y, edge x y → valley w x ≠ valley w y
  around : ∀ w y, edge w y → valley w y = peak w

namespace Cube
variable {d : ℕ}

private def coord (x : Point d) : Fin (d+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) 0 x.val

private lemma gap (x : Point d) : ∃ i j, coord x i + 10 ≤ coord x j := by
  obtain ⟨i, hi | hi⟩ := x.property.2
  · exact ⟨i.succ,0,by simp [coord,hi]⟩
  · exact ⟨0,i.succ,by simp [coord,hi]⟩

private lemma bound {x y : Point d} (h : Across x y) (i : Fin (d+1)) :
    -1 ≤ coord x i + coord y i ∧ coord x i + coord y i ≤ 1 := by
  cases i using Fin.cases with
  | zero => simp [coord]
  | succ j =>
    have hj := h j
    simp only [coord, Fin.cons_succ, neg] at hj ⊢
    omega

private def high (x : Point d) : Fin (d+1) :=
  (Finset.exists_max_image Finset.univ (coord x) Finset.univ_nonempty).choose

private lemma high_spec (x : Point d) (i : Fin (d+1)) :
    coord x i ≤ coord x (high x) :=
  (Finset.exists_max_image Finset.univ (coord x) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

private def score (w x : Point d) (i : Fin (d+1)) :=
  coord x i - if i = high w then 3 else 0

private def low (w x : Point d) : Fin (d+1) :=
  (Finset.exists_min_image Finset.univ (score w x) Finset.univ_nonempty).choose

private lemma low_spec (w x : Point d) (i : Fin (d+1)) :
    score w x (low w x) ≤ score w x i :=
  (Finset.exists_min_image Finset.univ (score w x) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

private lemma low_bound (w x : Point d) (i : Fin (d+1)) :
    coord x (low w x) ≤ coord x i + 3 := by
  have h := low_spec w x i
  unfold score at h
  split_ifs at h <;> omega

def flexibleMesh (hd : 0 < d) : Mesh (Fin (d+1)) (Point d) where
  edge := Across
  symm := across_symm
  full p proper a := by
    by_contra! h
    have hn : Fintype.card {x : Fin (d+1) // x ≠ a} = d := by
      rw [Fintype.card_subtype_compl (fun x => x = a), Fintype.card_subtype_eq,
        Fintype.card_fin, Nat.add_sub_cancel]
    let e := Fintype.equivFinOfCardEq hn
    obtain ⟨x,y,hxy,he⟩ := antipodal hd (fun x => e ⟨p x,h x⟩)
    exact proper x y hxy (congrArg Subtype.val (e.injective he))
  peak := high
  proper x y h he := by
    obtain ⟨i,j,hij⟩ := gap x
    have ha := high_spec x j
    rw [he] at ha
    have hb := high_spec y i
    have := bound h i
    have := bound h (high y)
    omega
  valley := low
  different w x he := by
    obtain ⟨i,j,hij⟩ := gap x
    have ha := low_bound w x i
    rw [he] at ha
    have hb := high_spec x j
    omega
  sound w x y h he := by
    obtain ⟨i,j,hij⟩ := gap x
    have ha := low_bound w x i
    rw [he] at ha
    have hb := low_bound w y j
    have := bound h j
    have := bound h (low w y)
    omega
  around w y h := by
    by_contra he
    have hl := low_spec w y (high w)
    simp only [score, ite_eq_right he, ite_true] at hl
    have hm := high_spec w (low w y)
    have := bound h (low w y)
    have := bound h (high w)
    omega

end Cube
end CriticalSets
