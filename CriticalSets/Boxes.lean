import CriticalSets.Placement

/-! Interpolation between consecutive sizes by partitioning auxiliary
arrays into rectangular boxes. Each split increases the order by one. -/

noncomputable section
namespace CriticalSets
open scoped Classical

variable {A X J : Type} {h : ℕ}

structure Boxes (A J : Type) (h : ℕ) (X : Type) where
  loc : X → A
  home : X → Address J h
  hit : X → J → Word h → Prop
  inside : ∀ v j, hit v j (home v j)
  full : ∀ a (l : Address J h), ∃ v, loc v = a ∧ ∀ j, hit v j (l j)
  unique : ∀ v y, loc v = loc y → ∀ l : Address J h, (∀ j, hit v j (l j)) →
    (∀ j, hit y j (l j)) → v = y

namespace Boxes
variable (Z : Boxes A J h X)

def start : Boxes A J h A where
  loc := id
  home _ _ _ := false
  hit _ _ _ := True
  inside _ _ := trivial
  full a _ := ⟨a,rfl,fun _ => trivial⟩
  unique _ _ he _ _ _ := he

lemma apart {x y : X} (he : Z.loc x = Z.loc y) (hn : x ≠ y) :
    ∃ j, ¬Z.hit y j (Z.home x j) := by
  by_contra! h
  exact hn (Z.unique _ _ he _ (Z.inside x) h)

lemma large [Fintype A] [Fintype J] [Fintype X]
    (hs : Fintype.card X < Fintype.card A * (2^h)^Fintype.card J) :
    ∃ x j u, Z.hit x j u ∧ u ≠ Z.home x j := by
  choose f hf using fun p : A × Address J h => Z.full p.1 p.2
  by_contra! he
  have hinj : Function.Injective f := by
    intro a b hab
    refine Prod.ext (by rw [← (hf a).1,← (hf b).1,hab]) ?_
    funext j
    rw [he _ _ _ ((hf a).2 j),he _ _ _ ((hf b).2 j),hab]
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Address,Word,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at hc
  exact hs.not_ge hc

/-- Split off the slice where coordinate j equals u. The distinguished
point of the original box remains in the other piece. -/
def split (x : X) (j : J) (u : Word h) (hu : Z.hit x j u) (hne : u ≠ Z.home x j) :
    Boxes A J h (Option X) where
  loc v := Z.loc (v.getD x)
  home v := match v with
    | none => Function.update (Z.home x) j u
    | some y => Z.home y
  hit v k t := Z.hit (v.getD x) k t ∧ match v with
    | none => k = j → t = u
    | some y => y = x → k = j → t ≠ u
  inside := by
    rintro (_|v) k
    · by_cases hk : k = j
      · subst k; simp [hu]
      · simp [hk,Z.inside]
    · refine ⟨Z.inside _ _,?_⟩
      rintro rfl rfl
      exact hne.symm
  full := by
    intro a l
    obtain ⟨v,hv,h⟩ := Z.full a l
    by_cases he : v = x ∧ l j = u
    · obtain ⟨rfl,he⟩ := he
      refine ⟨none,hv,fun k => ⟨h k,?_⟩⟩
      rintro rfl; exact he
    · refine ⟨some v,hv,fun k => ⟨h k,?_⟩⟩
      rintro rfl rfl hju
      exact he ⟨rfl,hju⟩
  unique := by
    intro v y he l hv hy
    have eq := Z.unique (v.getD x) (y.getD x) he l
      (fun k => (hv k).1) (fun k => (hy k).1)
    cases v <;> cases y
    · rfl
    · exact ((hy j).2 eq.symm rfl ((hv j).2 rfl)).elim
    · exact ((hv j).2 eq rfl ((hy j).2 rfl)).elim
    · exact congrArg some eq

theorem every (A J : Type) [Fintype A] [Fintype J] (h n : ℕ)
    (hl : Fintype.card A ≤ n) (hu : n ≤ Fintype.card A * (2^h)^Fintype.card J) :
    ∃ (X : Type) (_ : Fintype X), Fintype.card X = n ∧ Nonempty (Boxes A J h X) := by
  induction n, hl using Nat.le_induction with
  | base => exact ⟨A,_,rfl,⟨start⟩⟩
  | succ n _ ih =>
    obtain ⟨X,_,hx,⟨Z⟩⟩ := ih (by omega)
    obtain ⟨x,j,u,h₁,h₂⟩ := Z.large (by omega)
    exact ⟨Option X,inferInstance,by rw [Fintype.card_option,hx],⟨Z.split x j u h₁ h₂⟩⟩

end Boxes
end CriticalSets
