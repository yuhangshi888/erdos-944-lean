import CriticalSets.RegularBlock
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Combine any finite family of completed blocks, retaining every old edge. -/
namespace CriticalSets.Regular
open Finset SimpleGraph
open scoped Classical

variable {I : Type} {V : I → Type}
def assemble (T : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj x y := ∃ i a b, (T i).Adj a b ∧ x = ⟨i,a⟩ ∧ y = ⟨i,b⟩
  symm := ⟨by
    rintro x y ⟨i,a,b,h,rfl,rfl⟩
    exact ⟨i,b,a,h.symm,rfl,rfl⟩⟩
  loopless := ⟨by
    rintro x ⟨i,a,b,h,rfl,he⟩
    exact h.ne (by simpa using he)⟩

lemma assemble_adj (T : ∀ i, SimpleGraph (V i)) (i : I) (x y : V i) :
    (assemble T).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (T i).Adj x y := by
  constructor
  · rintro ⟨j,a,b,h,hx,hy⟩
    cases hx
    cases hy
    exact h
  exact fun h => ⟨i,x,y,h,rfl,rfl⟩

lemma localize (T : ∀ i, SimpleGraph (V i)) {i : I} {x : V i} {z : Σ i, V i}
    (h : (assemble T).Adj ⟨i,x⟩ z) : ∃ y, z = ⟨i,y⟩ ∧ (T i).Adj x y := by
  rcases h with ⟨j,a,b,h,hx,rfl⟩
  cases hx
  exact ⟨b,rfl,h⟩

theorem assembly_degree [Fintype I] [∀ i, Fintype (V i)]
    (T : ∀ i, SimpleGraph (V i)) (i : I) (x : V i) :
    (assemble T).degree ⟨i,x⟩ = (T i).degree x := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun y _ => ⟨i,y⟩) ?_ ?_ ?_
  · intro a ha
    simpa [assemble_adj] using ha
  · intro a _ b _ e
    simpa using e
  · intro z hz
    simp only [mem_neighborFinset] at hz
    obtain ⟨y,rfl,hy⟩ := localize T hz
    exact ⟨y,by simpa using hy,rfl⟩

lemma degree_add {X : Type} [Fintype X] (G T : SimpleGraph X) (h : Disjoint G T) (x : X) :
    (G ⊔ T).degree x = G.degree x + T.degree x := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree,neighborFinset_sup]
  apply card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun y h₁ h₂ =>
    SimpleGraph.disjoint_left.mp h x y (by simpa using h₁) (by simpa using h₂)

variable {X Y J : I → Type}
abbrev Space (X Y : I → Type) := Σ i, Block (X i) (Y i)

def supplement (W : ∀ i, Wiring (X i) (Y i)) : SimpleGraph (Space X Y) :=
  assemble (fun i => (W i).graph)

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] [∀ i, Fintype (J i)]

def core (i : I) (x : X i) : Space X Y := ⟨i,.inl x⟩
def pool (i : I) (a : Fin 5) (y : Y i) : Space X Y := ⟨i,.inr (a,y)⟩

/-- Local hypotheses on the graph *before* adding any completion edges. -/
structure Ready (G : SimpleGraph (Space X Y)) (p : ∀ i, X i → J i) (D H : ℕ) : Prop where
  pos : 0 < D
  half : D ≤ 2 * H
  size : ∀ i, H ≤ Fintype.card (Y i)
  space : ∀ i, Fintype.card (J i) * D + 2 * Fintype.card (X i) ≤ Fintype.card (Y i)
  evenPool : ∀ i, Even (Fintype.card (Y i) * H)
  evenCore : ∀ i, Even (∑ x : X i, (D - G.degree (core i x)))
  cap : ∀ i x, G.degree (core i x) ≤ D
  deficit : ∀ i a y, G.degree (pool i a y) + H = D
  separate : ∀ i a b, ¬G.Adj ⟨i,a⟩ ⟨i,b⟩

theorem regularize {G : SimpleGraph (Space X Y)} {p : ∀ i, X i → J i} {D H : ℕ}
    (h : Ready G p D H) :
    ∃ W : ∀ i, Wiring (X i) (Y i), (∀ i, (W i).Coherent (p i)) ∧
      Disjoint G (supplement W) ∧ (G ⊔ supplement W).IsRegularOfDegree D := by
  let r := fun i x => D - G.degree (core i x)
  choose W hW hdeg using fun i => Wiring.build (p i) (r i) D H h.pos h.half
    (fun x => Nat.sub_le _ _) (h.space i) (h.size i) (h.evenPool i) (h.evenCore i)
  have hd : Disjoint G (supplement W) := by
    rw [SimpleGraph.disjoint_left]
    rintro _ _ hxy ⟨i,a,b,_,rfl,rfl⟩
    exact h.separate i a b hxy
  refine ⟨W,hW,hd,?_⟩
  rintro ⟨i,z⟩
  rw [degree_add G _ hd]
  unfold supplement
  rw [assembly_degree,hdeg i]
  rcases z with x|⟨a,y⟩
  · exact Nat.add_sub_of_le (h.cap i x)
  · exact h.deficit i a y
end CriticalSets.Regular
