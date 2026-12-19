import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! A rank bound for private rainbow sets. We use the unsigned incidence
matrix over the field of two elements instead of signed determinants. -/

namespace CriticalSets
open Finset
open scoped Classical

variable {W C I : Type*} [DecidableEq C] [DecidableEq W]

private def mark (c : W → C) (a : C) (T : Finset W) : ZMod 2 :=
  if (T.image c).card = T.card ∧ a ∉ T.image c then 1 else 0

private lemma miss (c : W → C) (a : C) (B : Finset W)
    (h : ¬Set.InjOn c B) :
    ∑ x ∈ B, mark c a (B.erase x) = 0 := by
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, hEq, hne⟩ := h
  change x ∈ B at hx
  change y ∈ B at hy
  have e : ∀ z ∈ B, ∀ z' ∈ B, c z = c z' → z ≠ z' →
      (B.erase z).image c = B.image c := by
    intro z hz z' hz' h1 h2
    apply Subset.antisymm (image_mono c (erase_subset _ _))
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
    by_cases he : w = z
    · subst w
      exact mem_image.mpr ⟨z', mem_erase.mpr ⟨Ne.symm h2, hz'⟩, h1.symm⟩
    exact mem_image.mpr ⟨w, mem_erase.mpr ⟨he, hw⟩, rfl⟩
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨Ne.symm hne, hy⟩
  rw [← add_sum_erase _ _ hx, sum_eq_single_of_mem y hy']
  · unfold mark
    rw [e x hx y hy hEq hne, e y hy x hx hEq.symm (Ne.symm hne),
        card_erase_of_mem hx, card_erase_of_mem hy]
    split
    · decide
    · simp
  · intro z hz hzy
    have hzx := (mem_erase.mp hz).1
    have hf : ¬ Set.InjOn c ↑(B.erase z) := by
      intro inj
      exact hne (inj (mem_erase.mpr ⟨Ne.symm hzx, hx⟩)
        (mem_erase.mpr ⟨Ne.symm hzy, hy⟩) hEq)
    unfold mark
    rw [ite_eq_right (fun h => hf (injOn_of_card_image_eq h.1))]

private lemma hit (c : W → C) (a : C) (B : Finset W)
    (hinj : Set.InjOn c B) (ha : a ∈ B.image c) :
    ∑ x ∈ B, mark c a (B.erase x) = 1 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  rw [sum_eq_single_of_mem x hx]
  · have h : c x ∉ (B.erase x).image c := by
      intro hc
      obtain ⟨w, hw, he⟩ := mem_image.mp hc
      exact (mem_erase.mp hw).1 (hinj (mem_erase.mp hw).2 hx he)
    have hi : Set.InjOn c ↑(B.erase x) :=
      fun _ u _ v => hinj (mem_erase.mp u).2 (mem_erase.mp v).2
    simp [mark, card_image_of_injOn hi, h]
  · intro z _ hzx
    have h : c x ∈ (B.erase z).image c :=
      mem_image.mpr ⟨x, mem_erase.mpr ⟨Ne.symm hzx, hx⟩, rfl⟩
    simp [mark, h]

private theorem face_rank [Fintype C] [Fintype W] [Fintype I] (a : I → C) (T : Finset W) (c : I → W → C)
    (B : I → Finset W) (size : ∀ i, (B i).card = Fintype.card C)
    (rainbow : ∀ i j, Set.InjOn (c i) (B j) ↔ i = j)
    (omitColor : ∀ i x, x ∉ T → c i x = a i) :
    Fintype.card I ≤ T.card.choose (Fintype.card C - 1) := by
  let F := powersetCard (Fintype.card C - 1) T
  let v : I → (↥F → ZMod 2) := fun i U => mark (c i) (a i) U.val
  have h : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hj : ∑ x ∈ B j, ∑ i, g i * mark (c i) (a i) ((B j).erase x) = 0 := by
      apply sum_eq_zero
      intro x hx
      by_cases ht : (B j).erase x ⊆ T
      · have hu : (B j).erase x ∈ F :=
          mem_powersetCard.mpr ⟨ht, by rw [card_erase_of_mem hx, size]⟩
        have he := congrFun hg (⟨_, hu⟩ : ↥F)
        rw [sum_apply] at he
        exact he
      · obtain ⟨y,hy,hno⟩ := not_subset.mp ht
        apply sum_eq_zero
        intro i _
        have hmem : a i ∈ ((B j).erase x).image (c i) :=
          mem_image.mpr ⟨y,hy,omitColor i y hno⟩
        simp [mark,hmem]
    rw [sum_comm, sum_eq_single_of_mem j (mem_univ j)] at hj
    · have hjj := (rainbow j j).mpr rfl
      have hfull : (B j).image (c j) = univ :=
        eq_univ_of_card _ (by rw [card_image_of_injOn hjj, size])
      rw [← mul_sum, hit _ _ _ hjj (by rw [hfull]; exact mem_univ _), mul_one] at hj
      exact hj
    · intro i _ hij
      rw [← mul_sum, miss _ _ _ (mt (rainbow i j).mp hij), mul_zero]
  have hh := h.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe] at hh
  simpa [F] using hh

/-- Sharp anchored version. A face containing the anchor has zero
weight if that row's distinguished colour is the colour of the anchor. -/
theorem rainbow_anchored [Fintype C] [Fintype W] [Fintype I] (w : W) (c : I → W → C)
    (B : I → Finset W) (size : ∀ i, (B i).card = Fintype.card C)
    (rainbow : ∀ i j, Set.InjOn (c i) (B j) ↔ i = j) :
    Fintype.card I ≤ (Fintype.card W - 1).choose (Fintype.card C - 1) := by
  simpa only [card_erase_of_mem (mem_univ w), card_univ] using
    face_rank (fun i => c i w) (univ.erase w) c B size rainbow (by
      intro i x hx
      have he : x = w := by simpa using hx
      rw [he])

/-- Each row isolates one rainbow set. The rank uses sets of size one less
than the number of colours. -/
theorem rainbow_bound [Fintype C] [Fintype W] [Fintype I] (a : C) (c : I → W → C)
    (B : I → Finset W) (size : ∀ i, (B i).card = Fintype.card C)
    (rainbow : ∀ i j, Set.InjOn (c i) (B j) ↔ i = j) :
    Fintype.card I ≤ (Fintype.card W).choose (Fintype.card C - 1) := by
  simpa only [card_univ] using
    face_rank (fun _ => a) univ c B size rainbow (by simp)

end CriticalSets
