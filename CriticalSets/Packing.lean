import CriticalSets.Geometry
import Mathlib.Data.Fintype.Sigma

/-! Give each batch a set of coordinate values disjoint from all other
batches, and use the entire product of those sets as available space. -/

noncomputable section
namespace CriticalSets
open scoped Classical
open Fintype

variable {Y T J S G : Type} {m h : ℕ}

lemma word_count (h : ℕ) : card (Word h) = 2^h := by
  simp only [Word,card_fun,card_bool,card_fin]

lemma pack [Fintype Y] [Fintype T] [Fintype J] [DecidableEq T] (j₀ : J)
    (f : Y → T) (width : T → ℕ)
    (hw : ∑ t, width t ≤ 2^h)
    (hc : ∀ t, card {y // f y = t} ≤ (width t)^card J) :
    ∃ g : Y ↪ Address J h, ∀ x y j, g x j = g y j → f x = f y := by
  obtain ⟨col⟩ : Nonempty ((Σ t, Fin (width t)) ↪ Word h) :=
    Function.Embedding.nonempty_of_card_le (by simpa [card_sigma,word_count])
  have hmap : ∀ t : T, Nonempty ({y // f y = t} ↪ (J → Fin (width t))) :=
    fun t => Function.Embedding.nonempty_of_card_le (by rw [card_fun,card_fin]; exact hc t)
  let p := fun t => Classical.choice (hmap t)
  let e := Equiv.sigmaFiberEquiv f
  let g : (Σ t, {y // f y = t}) → Address J h :=
    fun z j => col ⟨z.1,p z.1 z.2 j⟩
  have split : ∀ x y j, g x j = g y j → x.1 = y.1 :=
    fun x y j he => (Sigma.mk.inj (col.injective he)).1
  have hi : Function.Injective g := by
    rintro ⟨t,x⟩ ⟨u,y⟩ he
    have eq : t = u := split _ _ j₀ (congrFun he j₀)
    subst u
    have hxy : p t x = p t y := funext fun j =>
      eq_of_heq (Sigma.mk.inj (col.injective (congrFun he j))).2
    rw [(p t).injective hxy]
  exact ⟨⟨g ∘ e.symm,hi.comp e.symm.injective⟩,fun _ _ j he => split _ _ j he⟩

lemma pack_copies [Fintype G] [Fintype T] [Fintype J] [DecidableEq T] (j₀ : J)
    (f : G → T) (width : T → ℕ)
    (hw : ∑ t, width t ≤ 2^h)
    (hc : ∀ t, card {y // f y = t} * m ≤ (width t)^card J) :
    ∃ g : (G × Fin m) ↪ Address J h, ∀ x y j, g x j = g y j → f x.1 = f y.1 := by
  refine pack j₀ (fun p : G × Fin m => f p.1) width hw ?_
  intro t
  let i : {p : G × Fin m // f p.1 = t} → {y // f y = t} × Fin m :=
    fun p => (⟨p.val.1,p.property⟩,p.val.2)
  have hi : Function.Injective i :=
    fun _ _ he => Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj he).1) (Prod.mk.inj he).2)
  apply le_trans (card_le_of_injective i hi)
  rw [card_prod,card_fin]
  exact hc t

end CriticalSets
