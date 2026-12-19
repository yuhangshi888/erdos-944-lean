import CriticalSets.RegularAssembly
/-! A triangle check independent of the paper's directed edges. -/
namespace CriticalSets.Regular
open SimpleGraph
open scoped Classical
variable {X Y : Type}

def part : Block X Y → Fin 5
  | .inl _ => 1
  | .inr (i,_) => i

def Next (a b : Fin 5) : Prop := a + 1 = b ∨ b + 1 = a

private lemma forward {W : Wiring X Y} {x y : Block X Y} (h : W.arc x y) :
    Next (part x) (part y) := by
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
  · cases h
  · fin_cases j <;> simp [Wiring.arc] at h; exact (by unfold Next; decide : Next 1 0)
  · simp [Wiring.arc] at h
  · fin_cases i <;> fin_cases j <;> simp [Wiring.arc] at h <;> simp only [part] <;>
      unfold Next <;> decide

lemma adjacent_part {W : Wiring X Y} {x y : Block X Y} (h : W.graph.Adj x y) :
    Next (part x) (part y) := by
  rcases h with h|h
  · exact forward h
  · exact Or.symm (forward h)

variable {I : Type} {A B : I → Type}

/-- Endpoints of each permitted new edge have no common old neighbor.
It suffices to check this on different parts of one block. -/
def Apart (G : SimpleGraph (Space A B)) : Prop :=
  ∀ (i : I) (x y : Block (A i) (B i)) (z : Space A B), part x ≠ part y →
    G.Adj ⟨i,x⟩ z → G.Adj ⟨i,y⟩ z → False

lemma triangle_after {G : SimpleGraph (Space A B)} (W : ∀ i, Wiring (A i) (B i))
    (h0 : G.CliqueFree 3) (hs : ∀ i a b, ¬G.Adj ⟨i,a⟩ ⟨i,b⟩) (ha : Apart G) :
    (G ⊔ supplement W).CliqueFree 3 := by
  have h1 : ∀ x y z, (supplement W).Adj x y → G.Adj y z → G.Adj z x → False := by
    rintro _ _ z ⟨i,a,b,h,rfl,rfl⟩ hy hz
    apply ha i a b z _ hz.symm hy
    intro he
    have ht := adjacent_part h
    rw [he] at ht
    exact (by unfold Next; decide : ∀ a : Fin 5, ¬ Next a a) _ ht
  have h2 : ∀ x y z, (supplement W).Adj x y → (supplement W).Adj y z →
      (G ⊔ supplement W).Adj z x → False := by
    rintro _ _ z ⟨i,a,b,h,rfl,rfl⟩ hy hz
    obtain ⟨c,rfl,hbc⟩ := localize _ hy
    rcases hz with hz|hz
    · exact hs i c a hz
    have hca := (assemble_adj (V := fun t => Block (A t) (B t)) (fun t => (W t).graph) i c a).mp hz
    exact (by unfold Next; decide : ∀ i j k : Fin 5, Next i j → Next j k → ¬ Next k i)
      _ _ _ (adjacent_part h) (adjacent_part hbc) (adjacent_part hca)
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp ht
  have hzx := hxz.symm
  rcases hxy with e|e <;> rcases hyz with f|f <;> rcases hzx with g|g
  · exact h0 _ (is3Clique_iff.mpr ⟨x,y,z,e,g.symm,f,rfl⟩)
  · exact h1 _ _ _ g e f
  · exact h1 _ _ _ f g e
  · exact h2 _ _ _ f g (Or.inl e)
  · exact h1 _ _ _ e f g
  · exact h2 _ _ _ g e (Or.inl f)
  · exact h2 _ _ _ e f (Or.inl g)
  · exact h2 _ _ _ e f (Or.inr g)
end CriticalSets.Regular
