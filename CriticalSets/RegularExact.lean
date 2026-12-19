import CriticalSets.RegularTriangle

/-! Colorability before and after regularization. A palette certificate is checked
on the old graph and on parts, without reference to the edges to be constructed. -/
namespace CriticalSets.Regular
open Finset SimpleGraph
open scoped Classical
variable {I : Type} {X Y J : I → Type} {q s D H : ℕ}

def Palette (G : SimpleGraph (Space X Y)) (p : ∀ i, X i → J i) (q : ℕ)
    (ok : Space X Y → Space X Y → Prop) : Prop :=
  ∀ σ : ∀ i, Y i → Option (J i), ∃ c : Space X Y → Fin q,
    (∀ x y, ok x y → G.Adj x y → c x ≠ c y) ∧
    (∀ i a b u v, Next a b → ok (pool i a u) (pool i b v) →
      c (pool i a u) ≠ c (pool i b v)) ∧
    (∀ i x y, σ i y = some (p i x) → ok (core i x) (pool i 0 y) →
      c (core i x) ≠ c (pool i 0 y))

variable {G : SimpleGraph (Space X Y)} {p : ∀ i, X i → J i}

lemma paint {ok : Space X Y → Space X Y → Prop} (sym : ∀ x y, ok x y → ok y x)
    (pal : Palette G p q ok) {W : ∀ i, Wiring (X i) (Y i)}
    (hw : ∀ i, (W i).Coherent (p i)) :
    ∃ c : Space X Y → Fin q, ∀ x y, ok x y → (G ⊔ supplement W).Adj x y → c x ≠ c y := by
  have hs : ∀ i y, ∃ j : Option (J i), ∀ x, y ∈ (W i).feed x → j = some (p i x) := by
    intro i y
    by_cases h : ∃ x, y ∈ (W i).feed x
    · obtain ⟨x,hx⟩ := h
      exact ⟨some (p i x),fun z hz => congrArg some (hw i x z y hx hz)⟩
    · exact ⟨none,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose σ hσ using hs
  obtain ⟨c,hc,hb,he⟩ := pal σ
  have arc : ∀ i a b, (W i).arc a b → ok ⟨i,a⟩ ⟨i,b⟩ → c ⟨i,a⟩ ≠ c ⟨i,b⟩ := by
    rintro i (x|⟨j,x⟩) (y|⟨l,y⟩) h ha
    · cases h
    · fin_cases l <;> simp [Wiring.arc] at h
      exact he i x y (hσ i y x h) ha
    · simp [Wiring.arc] at h
    · exact hb i j l x y (adjacent_part (W := W i) (x := .inr (j,x)) (y := .inr (l,y))
        (Or.inl h)) ha
  refine ⟨c,?_⟩
  rintro x y ho (g|⟨i,a,b,h,rfl,rfl⟩)
  · exact hc x y ho g
  · rcases h with h|h
    · exact arc i a b h ho
    exact (arc i b a h (sym _ _ ho)).symm

/-- Precisely the edge deletion threshold s, with a witness of size s. -/
def Exact {V : Type} (G : SimpleGraph V) (q s : ℕ) : Prop :=
  Qualifies G q s ∧ ∃ F : Finset (Sym2 V), (↑F : Set _) ⊆ G.edgeSet ∧ F.card = s ∧
    (G.deleteEdges ↑F).Colorable q

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] [∀ i, Fintype (J i)] [Nonempty (Space X Y)]

private lemma reg_convert {V : Type} (T : SimpleGraph V) {i j : T.LocallyFinite}
    (h : @IsRegularOfDegree V T i D) : @IsRegularOfDegree V T j D := by
  have e : i = j := Subsingleton.elim _ _
  rwa [← e]

theorem finish (h : Ready G p D H) (ht : G.CliqueFree 3) (ha : Apart G)
    (hs : 0 < s)
    (resist : ∀ F : Finset (Sym2 (Space X Y)), F.card < s → ¬(G.deleteEdges ↑F).Colorable q)
    (holes : ∀ v, Palette G p q (fun x y => x ≠ v ∧ y ≠ v))
    (F : Finset (Sym2 (Space X Y))) (hF : (↑F : Set _) ⊆ G.edgeSet) (hsize : F.card = s)
    (mark : Palette G p q (fun x y => s(x,y) ∉ F)) :
    ∃ T : SimpleGraph (Space X Y), G ≤ T ∧ T.IsRegularOfDegree D ∧ T.CliqueFree 3 ∧
      Exact T q s := by
  obtain ⟨W,hw,_,hd⟩ := regularize h
  let T := G ⊔ supplement W
  have sub : G ≤ T := le_sup_left
  refine ⟨T,sub,reg_convert T hd,triangle_after W ht h.separate ha,?_,F,?_,hsize,?_⟩
  · apply qualifies_of_punctures _ hs
    · intro E he co
      obtain ⟨c⟩ := co
      exact resist E he ⟨Coloring.mk c (fun hxy => c.valid (deleteEdges_mono sub hxy))⟩
    · intro v
      obtain ⟨c,hc⟩ := paint (fun _ _ h => h.symm) (holes v) hw
      exact ⟨c,fun x y hx hy => hc x y ⟨hx,hy⟩⟩
  · exact fun _ e => edgeSet_mono sub (hF e)
  · obtain ⟨c,hc⟩ := paint (fun _ _ m => by rwa [Sym2.eq_swap]) mark hw
    exact ⟨Coloring.mk c fun {x y} hxy =>
      hc x y (deleteEdges_adj.mp hxy).2 (deleteEdges_adj.mp hxy).1⟩

end CriticalSets.Regular
