import CriticalSets.Sampling
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! The vertex-criticality and edge deletion conditions, explicitly in terms
of Mathlib's chromatic number. The threshold `s` is one more than `r`. -/

namespace CriticalSets
open Finset SimpleGraph
open scoped Classical

variable {X : Type*} {q s : ℕ} {G : SimpleGraph X}

/-- A (q+1, s-1)-graph. Edge sets are sets of unordered pairs. -/
def Qualifies (G : SimpleGraph X) (q s : ℕ) : Prop :=
  G.chromaticNumber = ↑q + 1 ∧
  (∀ v, (G.induce {x | x ≠ v}).chromaticNumber = ↑q) ∧
  (∀ F : Finset (Sym2 X), (↑F : Set _) ⊆ G.edgeSet → F.card < s →
    (G.deleteEdges ↑F).chromaticNumber = ↑q + 1)

/-- A colour is also assigned to the hole. Its value is ignored. -/
def Punctures (G : SimpleGraph X) (q : ℕ) :=
  ∀ v : X, ∃ c : X → Fin q, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y

theorem extra_color (G : SimpleGraph X) (v : X)
    (h : (G.induce {x | x ≠ v}).Colorable q) : G.Colorable (q+1) := by
  obtain ⟨c⟩ := h
  let b := fun x : X => if h : x ≠ v then (c ⟨x,h⟩).castSucc else Fin.last q
  refine ⟨Coloring.mk b ?_⟩
  intro x y hxy
  by_cases hx : x ≠ v
  · by_cases hy : y ≠ v
    · have he := c.valid (induce_adj.mpr hxy :
        (G.induce {x | x ≠ v}).Adj ⟨x,hx⟩ ⟨y,hy⟩)
      simpa [b, hx, hy] using he
    · simp only [b, dite_eq_left hx, dite_eq_right hy]; exact Fin.castSucc_ne_last _
  · have hy : y ≠ v := by exact fun h => hxy.ne ((not_not.mp hx).trans h.symm)
    simpa only [b, dite_eq_right hx, dite_eq_left hy] using (Fin.castSucc_ne_last (c ⟨y,hy⟩)).symm

/-- It suffices to exhibit proper punctured colourings and a contradiction
to every q-colouring after less than s deletions. -/
theorem qualifies_of_punctures [Nonempty X] (hp : Punctures G q) (hs : 0 < s)
    (he : ∀ F : Finset (Sym2 X), F.card < s → ¬(G.deleteEdges ↑F).Colorable q) :
    Qualifies G q s := by
  have hc : ∀ v, (G.induce {x | x ≠ v}).Colorable q := by
    intro v
    obtain ⟨c,h⟩ := hp v
    exact ⟨Coloring.mk (fun x => c x.val) (fun {x y} hxy => h _ _ x.property y.property hxy)⟩
  have hn : ¬G.Colorable q := by
    simpa using he ∅ (by simpa using hs)
  obtain ⟨v⟩ := ‹Nonempty X›
  have hc' := extra_color G v (hc v)
  refine ⟨chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hc', hn⟩, ?_, ?_⟩
  · intro u
    apply le_antisymm (hc u).chromaticNumber_le
    apply le_chromaticNumber_iff_colorable.mpr
    intro r hr
    by_contra! h
    apply hn
    exact Colorable.mono h (extra_color G u hr)
  · intro F _ hF
    apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
    obtain ⟨c⟩ := hc'
    exact ⟨⟨Coloring.mk c (fun h => c.valid (deleteEdges_adj.mp h).1)⟩, he _ hF⟩

theorem Qualifies.punctures (h : Qualifies G q s) (hq : 0 < q) :
    Punctures G q := by
  intro v
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (h.2.1 v).le
  refine ⟨fun x => if a : x ≠ v then c ⟨x,a⟩ else ⟨0,hq⟩, ?_⟩
  intro x y hx hy hxy
  have he := c.valid (induce_adj.mpr hxy :
    (G.induce {x | x ≠ v}).Adj ⟨x,hx⟩ ⟨y,hy⟩)
  simpa [hx,hy] using he

lemma many_neighbors [Fintype X] (h : Qualifies G q s)
    (v : X) (c : X → Fin q)
    (hc : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) (a : Fin q) :
    s ≤ (univ.filter (fun x => G.Adj v x ∧ c x = a)).card := by
  let S := univ.filter (fun x => G.Adj v x ∧ c x = a)
  let F := S.image (fun x => s(v,x))
  have hsub : (↑F : Set _) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hx).2.1
  by_contra! hf
  have hF : F.card < s := lt_of_le_of_lt card_image_le hf
  apply (chromaticNumber_eq_iff_colorable_not_colorable.mp (h.2.2 F hsub hF)).2
  refine ⟨Coloring.mk (fun x => if x = v then a else c x) ?_⟩
  intro x y hxy
  obtain ⟨ha, hb⟩ := deleteEdges_adj.mp hxy
  by_cases hx : x = v
  · subst x
    rw [ite_eq_left rfl, ite_eq_right ha.symm.ne]
    intro e
    exact hb (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,ha,e.symm⟩, rfl⟩)
  by_cases hy : y = v
  · subst y
    rw [ite_eq_right hx, ite_eq_left rfl]
    intro e
    exact hb (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,ha.symm,e⟩, Sym2.eq_swap⟩)
  rw [ite_eq_right hx, ite_eq_right hy]
  exact hc _ _ hx hy ha

/-- Each colour in a punctured colouring occupies at least s
neighbours of the deleted vertex. -/
theorem minimum_degree [Fintype X] [Nonempty X] [DecidableRel G.Adj]
    (hq : 0 < q) (h : Qualifies G q s) : q*s ≤ G.minDegree := by
  refine G.le_minDegree_of_forall_le_degree _ ?_
  intro v
  obtain ⟨c,hc⟩ := h.punctures hq v
  calc
    _ = ∑ _a : Fin q, s := by simp
    _ ≤ ∑ a : Fin q, ((G.neighborFinset v).filter (fun x => c x = a)).card := by
      apply sum_le_sum
      intro a _
      apply (many_neighbors h v c hc a).trans
      apply card_le_card
      intro y hy
      simpa using hy
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp

/-- The upper half of the order theorem. The exponent is encoded as
s^(q-1) = O_q(n^(q-2)), for n = |X| and k = q+1. -/
theorem upper_bound [Fintype X] [Nonempty X] (hq : 2 ≤ q) (h : Qualifies G q s) :
    s ^ (q-1) ≤ 4 * (4*q+1) ^ (q-1) * (Fintype.card X) ^ (q-2) := by
  by_cases hs : s = 0
  · rw [hs, zero_pow (by omega : q-1 ≠ 0)]
    exact Nat.zero_le _
  choose c hc using h.punctures (by omega)
  let N := fun v j => univ.filter (fun x => G.Adj v x ∧ c v x = j)
  have hv : ∀ v j x, x ∈ N v j → c v x = j := fun _ _ _ h => (mem_filter.mp h).2.2
  have he : ∀ u v, u ≠ v → ∀ j x, x ∈ N v j → x ≠ u → c u x ≠ c u v := by
    intro u v huv j x hx hxu
    exact hc u x v hxu huv.symm (mem_filter.mp hx).2.1.symm
  have hn : ∀ v j, s ≤ (N v j).card := fun v j => many_neighbors h v (c v) (hc v) j
  simpa using sample_bound (⟨0,by omega⟩ : Fin q) (by simpa using hq)
    c N hv he (Nat.pos_of_ne_zero hs) hn Fintype.card_pos

end CriticalSets
