import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Rigidity of the graph of functions adjacent when they disagree everywhere. -/
noncomputable section
namespace CriticalSets
open Finset
open scoped Classical

variable {C S : Type*} [Fintype C]

lemma other_two (h : 3 ≤ Fintype.card C) (a b : C) : ∃ c, c ≠ a ∧ c ≠ b := by
  have ht : ({a,b} : Finset C).card < (univ : Finset C).card := by
    have hle := card_insert_le a ({b} : Finset C)
    rw [card_singleton] at hle
    rw [card_univ]
    omega
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card ht
  exact ⟨c, by simpa using hc⟩

/-- If a word is assembled from two adjacent words, its colour is one
of the colours of those words. -/
private lemma splice (P : (S → C) → C)
    (proper : ∀ x y, (∀ i, x i ≠ y i) → P x ≠ P y)
    (a b : C) (hab : a ≠ b) (x y z : S → C)
    (h : ∀ i, x i ≠ y i) (hz : ∀ i, z i = x i ∨ z i = y i) :
    P z = P x ∨ P z = P y := by
  have aux : ∀ i, ∃ e : Equiv.Perm C, e a = x i ∧ e b = y i := by
    intro i
    let f := fun t : Bool => if t then b else a
    let g := fun t : Bool => if t then y i else x i
    have hf : Function.Injective f := by
      rintro (_|_) (_|_) he <;> first | rfl | exact (hab he).elim | exact (hab he.symm).elim
    have hg : Function.Injective g := by
      rintro (_|_) (_|_) he <;> first | rfl | exact (h i he).elim | exact (h i he.symm).elim
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    exact ⟨e,he false,he true⟩
  choose e ha hb using aux
  let row := fun c i => e i c
  have hr : Function.Injective (fun c => P (row c)) :=
    fun _ _ he => Classical.byContradiction fun hn => proper _ _ (fun i => (e i).injective.ne hn) he
  obtain ⟨u,hu⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hr,rfl⟩).2 (P z)
  change P (row u) = P z at hu
  have hh : ¬∀ i, row u i ≠ z i := fun all => proper _ _ all hu
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  rcases hz i with h'|h'
  · have : u = a := (e i).injective (hi.trans (h'.trans (ha i).symm))
    rw [this, show row a = x from funext ha] at hu
    exact Or.inl hu.symm
  · have : u = b := (e i).injective (hi.trans (h'.trans (hb i).symm))
    rw [this, show row b = y from funext hb] at hu
    exact Or.inr hu.symm

private lemma transfer (P : (S → C) → C)
    (proper : ∀ x y, (∀ i, x i ≠ y i) → P x ≠ P y)
    (i : S) (x y z : S → C) (hd : P x ≠ P y)
    (hxy : ∀ j, j ≠ i → x j = y j)
    (hz : z i = x i) (ho : ∀ j, j ≠ i → z j ≠ x j) : P z = P x := by
  have hn : x i ≠ y i := fun he => hd (congrArg P (funext fun j => by
    by_cases e : j = i
    · rwa [e]
    · exact hxy j e))
  have h : ∀ j, y j ≠ z j := by
    intro j
    by_cases e : j = i
    · rw [e,hz]; exact hn.symm
    · rw [← hxy j e]; exact (ho j e).symm
  have hm : ∀ j, x j = y j ∨ x j = z j := by
    intro j
    by_cases e : j = i
    · right; rw [e,hz]
    · exact Or.inl (hxy j e)
  exact ((splice P proper _ _ hn y z x h hm).resolve_left hd).symm

private lemma fibre (hq : 3 ≤ Fintype.card C) (P : (S → C) → C)
    (proper : ∀ x y, (∀ i, x i ≠ y i) → P x ≠ P y)
    (i : S) (x y : S → C) (hd : P x ≠ P y)
    (hxy : ∀ j, j ≠ i → x j = y j) (z : S → C) (hz : z i = x i) :
    P z = P x := by
  choose c h₁ h₂ using fun j => other_two hq (x j) (z j)
  let u := Function.update c i (x i)
  let v := Function.update c i (y i)
  have hu : P u = P x := transfer P proper i x y u hd hxy (by simp [u])
    (fun j h => by simpa [u,Function.update_of_ne h] using h₁ j)
  have hv : P v = P y := transfer P proper i y x v hd.symm
    (fun j h => (hxy _ h).symm) (by simp [v])
    (fun j h => by simpa [v,Function.update_of_ne h,← hxy _ h] using h₁ j)
  have huv : P u ≠ P v := by rwa [hu,hv]
  rw [← hu]
  exact transfer P proper i u v z huv
    (fun j h => by simp [u,v,Function.update_of_ne h]) (by simp [u,hz])
    (fun j h => by simpa [u,Function.update_of_ne h] using (h₂ j).symm)

variable [Fintype S]

theorem table_rigidity (hq : 3 ≤ Fintype.card C) (P : (S → C) → C)
    (proper : ∀ x y, (∀ i, x i ≠ y i) → P x ≠ P y)
    (norm : ∀ a, P (fun _ => a) = a) : ∃ i, ∀ x, P x = x i := by
  have pivot : ∃ i x y, P x ≠ P y ∧ ∀ j, j ≠ i → x j = y j := by
    by_contra! h
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
    obtain ⟨b,hb,_⟩ := other_two hq a a
    let w (s : Finset S) := fun i => if i ∈ s then b else a
    have hw : ∀ s, P (w s) = a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa [w] using norm a
      | @insert i s _ ih =>
        rw [← ih]
        by_contra hh
        obtain ⟨j,hj,hne⟩ := h i _ _ hh
        simp [w,hj] at hne
    have hb' := hw univ
    simp [w,norm] at hb'
    exact hb hb'
  obtain ⟨i,x,y,hd,hxy⟩ := pivot
  refine ⟨i,?_⟩
  intro z
  by_cases hz : z i = x i
  · rw [fibre hq P proper i x y hd hxy z hz,
        ← fibre hq P proper i x y hd hxy (fun _ => z i) hz, norm]
  let t := Function.update x i (z i)
  have ht : P t ≠ P x := by
    choose c hc _ using fun j => other_two hq (t j) (t j)
    let u := Function.update c i (x i)
    have hu := fibre hq P proper i x y hd hxy u (by simp [u])
    rw [← hu]
    apply proper
    intro j
    by_cases hj : j = i
    · simpa [hj,u,t] using hz
    · simpa [u,Function.update_of_ne hj] using (hc j).symm
  have htx : ∀ j, j ≠ i → t j = x j := fun j h => Function.update_of_ne h _ _
  have ht0 : z i = t i := by simp [t]
  rw [fibre hq P proper i t x ht htx z ht0,
      ← fibre hq P proper i t x ht htx (fun _ => z i) ht0,norm]

end CriticalSets
