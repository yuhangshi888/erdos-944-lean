import CriticalSets.Mesh
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

/-! Finite nonconstant tests on two terminals and a balanced auxiliary set.
All orderings of each test are harmless. -/
noncomputable section
namespace CriticalSets
open Finset
open scoped Classical

def Mixed {C : Type*} (p : C → C) : Prop := ∀ a, ¬∀ i, p i = a

variable {C : Type*} [Fintype C]

theorem different_injection (f : C → C) (h : Mixed f) :
    ∃ g : C → C, Function.Injective g ∧ ∀ i, g i ≠ f i := by
  let sets := fun i => univ.erase (f i)
  suffices h₁ : ∀ A : Finset C, A.card ≤ (A.biUnion sets).card by
    obtain ⟨g,hg,h'⟩ := (all_card_le_biUnion_card_iff_existsInjective' sets).mp h₁
    exact ⟨g,hg,fun i => (mem_erase.mp (h' i)).1⟩
  intro A
  by_cases ha : A.card = Fintype.card C
  · have he : A.biUnion sets = univ := by
      rw [eq_univ_of_card _ ha]
      apply eq_univ_of_forall
      intro a
      have hn := h a
      push Not at hn
      obtain ⟨i,hi⟩ := hn
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨hi.symm,mem_univ _⟩⟩
    rw [he,card_univ,ha]
  by_cases he : A.Nonempty
  · obtain ⟨i,hi⟩ := he
    have hs : sets i ⊆ A.biUnion sets := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    apply le_trans _ (card_le_card hs)
    unfold sets
    rw [card_erase_of_mem (mem_univ _),card_univ]
    have := card_le_univ A
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

namespace Tests

abbrev Extras (C : Type*) [Fintype C] := C × Fin (Fintype.card C - 1)
abbrev Others (z : Bool ↪ C) := {i : C // i ∉ Set.range z}
abbrev Test (z : Bool ↪ C) := (C ↪ Extras C) ⊕ (Others z ↪ Extras C)

variable (z : Bool ↪ C)

def input : Test z → C → Bool ⊕ Extras C
  | .inl f, i => .inr (f i)
  | .inr g, i => if h : i ∈ Set.range z then .inl h.choose else .inr (g ⟨i,h⟩)

lemma first (g : Others z ↪ Extras C) (b : Bool) :
    input z (.inr g) (z b) = .inl b := by
  have h : z b ∈ Set.range z := Set.mem_range_self _
  rw [input, dite_eq_left h, z.injective h.choose_spec]

lemma other (g : Others z ↪ Extras C) (i : Others z) :
    input z (.inr g) i.val = .inr (g i) := by
  rw [input, dite_eq_right i.property]

def vector (p : Bool → C) (x : Extras C → C) (t : Test z) : C → C :=
  fun i => Sum.elim p x (input z t i)

lemma force (p : Bool → C) (x : Extras C → C)
    (h : ∀ t, Mixed (vector z p x t)) : p false ≠ p true := by
  intro he
  let S (a : C) := univ.filter (fun i => x i = a)
  let d := Fintype.card C - 1
  have ha : 2 ≤ Fintype.card C := by
    simpa using Fintype.card_le_of_injective _ z.injective
  have hb : ∀ a, (S a).card ≤ d := by
    intro a
    by_contra! hl
    have hi : Fintype.card C ≤ Fintype.card (S a) := by
      rw [Fintype.card_coe]; dsimp [d] at hl; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hi
    let g := f.trans (Function.Embedding.subtype (fun i => i ∈ S a))
    exact h (.inl g) a (fun i => (mem_filter.mp (f i).property).2)
  have hd : ∀ a, d ≤ (S a).card := by
    intro a
    by_contra! hlt
    have hsm := sum_lt_sum (s := univ) (f := fun i => (S i).card) (g := fun _ => d)
      (fun i _ => hb i) ⟨a,mem_univ _,hlt⟩
    have heq := sum_fiberwise univ x (fun _ => (1:ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ] at heq
    change (∑ i, (S i).card) = Fintype.card (Extras C) at heq
    rw [heq, sum_const, card_univ, smul_eq_mul] at hsm
    simp [Extras, d] at hsm
  have hJ : Fintype.card (Others z) ≤ Fintype.card (S (p false)) := by
    rw [Fintype.card_coe]
    apply le_trans _ (hd _)
    exact Nat.le_sub_one_of_lt (Fintype.card_subtype_lt (x := z false)
      (fun a => a ⟨false,rfl⟩))
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hJ
  let g' := g.trans (Function.Embedding.subtype (fun i => i ∈ S (p false)))
  apply h (.inr g') (p false)
  intro i
  by_cases hi : i ∈ Set.range z
  · obtain ⟨b,rfl⟩ := hi
    rw [vector,first]
    cases b
    · rfl
    · exact he.symm
  · rw [vector, other z g' ⟨i,hi⟩]
    exact (mem_filter.mp (g ⟨i,hi⟩).property).2

lemma balanced_mixed (p : Bool → C) (hp : p false ≠ p true) (e : Equiv.Perm (Extras C))
    (t : Test z) : Mixed (vector z p (fun x => (e x).1) t) := by
  intro a ha
  cases t with
  | inl f =>
    have hi : Function.Injective (fun i => (e (f i)).2) := by
      intro i j hij
      exact f.injective (e.injective (Prod.ext ((ha i).trans (ha j).symm) hij))
    have hle := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hle
    have hgt := Fintype.card_le_of_injective _ z.injective
    rw [Fintype.card_bool] at hgt
    omega
  | inr g =>
    have hx := ha (z false)
    have hy := ha (z true)
    rw [vector,first] at hx hy
    exact hp (hx.trans hy.symm)

lemma prescribe {A : Type*} [Finite A] (f : A ↪ Extras C) (v : A → C)
    (hv : Function.Injective v) (h₂ : 2 ≤ Fintype.card C) :
    ∃ e : Equiv.Perm (Extras C), ∀ i, (e (f i)).1 = v i := by
  let g := fun i => ((v i, ⟨0,by omega⟩) : Extras C)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g f.injective
    (fun _ _ h => hv (congrArg Prod.fst h))
  exact ⟨e,fun i => by rw [he]⟩

lemma special (p : Bool → C) (hp : p false ≠ p true) (t : Test z) :
    ∃ x : Extras C → C, (∀ t', Mixed (vector z p x t')) ∧ Function.Injective (vector z p x t) := by
  have h₂ : 2 ≤ Fintype.card C := by
    simpa using Fintype.card_le_of_injective _ z.injective
  cases t with
  | inl f =>
    obtain ⟨e,h⟩ := prescribe f id Function.injective_id h₂
    exact ⟨_,balanced_mixed z p hp e,fun i j he =>
      (h i).symm.trans (he.trans (h j))⟩
  | inr g =>
    have hp' : Function.Injective p := by
      intro i j h
      cases i <;> cases j <;> first | rfl | exact (hp h).elim | exact (hp h.symm).elim
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair z p z.injective hp'
    obtain ⟨e,h⟩ := prescribe g (fun i => σ i.val)
      (σ.injective.comp Subtype.val_injective) h₂
    refine ⟨_,balanced_mixed z p hp e,?_⟩
    have hv : vector z p (fun x => (e x).1) (.inr g) = σ := by
      funext i
      by_cases hi : i ∈ Set.range z
      · obtain ⟨b,rfl⟩ := hi
        rw [vector,first,hσ]; rfl
      · rw [vector, other z g ⟨i,hi⟩]
        exact h ⟨i,hi⟩
    rw [hv]
    exact σ.injective

end Tests
end CriticalSets
