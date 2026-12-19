import CriticalSets.Boxes

/-! Ordinary arrays for groups, lines for single vertices, and auxiliary
partitions for the order adjustment. -/

noncomputable section
namespace CriticalSets
open scoped Classical

abbrev Copies (C B : Type) := Arm × Tag C B
abbrev Aux (C B : Type) (E : ℕ) := Copies C B × Fin E
abbrev Ground (C B J X : Type) (h : ℕ) :=
  (Copies C B × Word h) ⊕ (Copies C B × Address J h) ⊕ X

namespace Geometry
variable {C B J X S G : Type} {E h m : ℕ}
variable (Z : Boxes (Aux C B E) J h X) (P : Palette C J)

def loc : Ground C B J X h → Arm × Name C B E
  | .inl (a,_) => (a.1,Name.line a.2)
  | .inr (.inl (a,_)) => (a.1,Name.grid a.2)
  | .inr (.inr x) => ((Z.loc x).1.1,Name.extra (Z.loc x).1.2 (Z.loc x).2)

def home : Ground C B J X h → Address J h
  | .inl (_,w) => fun _ => w
  | .inr (.inl (_,l)) => l
  | .inr (.inr x) => Z.home x

def hit : Ground C B J X h → J → Word h → Prop
  | .inl (_,w),_,t => w = t
  | .inr (.inl (_,l)),j,t => l j = t
  | .inr (.inr x),j,t => Z.hit x j t

def slots : Slots P B E h (Ground C B J X h) where
  loc := loc Z
  home := home Z
  hit := hit Z
  inside := by
    rintro (_|(_|x)) j
    · rfl
    · rfl
    · exact Z.inside _ _
  full := by
    rintro i ⟨t,(_|e)⟩ l
    · rename_i b
      cases b
      · refine ⟨.inl ((i,t),l P.j₀),rfl,fun c => ?_⟩
        change l P.j₀ = l (Name.axis P (Name.line (E:=E) t) c)
        simp [Name.axis]
      · exact ⟨.inr (.inl ((i,t),l)),rfl,fun _ => rfl⟩
    · obtain ⟨x,hx,hl⟩ := Z.full ((i,t),e) l
      exact ⟨.inr (.inr x),by simp [loc,hx,Name.extra],fun _ => hl _⟩
  line := by
    rintro (⟨⟨i,a⟩,w⟩|(u|x)) (⟨⟨k,b⟩,v⟩|(r|y)) he hn t ht ht' <;>
      simp [loc,Name.narrow,Name.line,Name.grid,Name.extra,hit] at he hn ht ht' ⊢
    exact ⟨he,ht.trans ht'.symm⟩
  apart := by
    rintro (s|(⟨⟨i,a⟩,l⟩|x)) (t|(⟨⟨k,b⟩,r⟩|y)) he hn hne <;>
      simp [loc,Name.narrow,Name.line,Name.grid,Name.extra,hit,home] at he hn hne ⊢
    · obtain ⟨rfl,rfl⟩ := he
      by_contra! ha
      exact hne rfl rfl (funext ha).symm
    · exact Z.apart (Prod.ext (Prod.ext he.1 he.2.1) he.2.2) hne

variable (D : Design C B J E h S G) (single : S ↪ Word h) (group : (G × Fin m) ↪ Address J h)

def put : UnitsOf S G m ↪ Ground C B J X h where
  toFun
    | .inl s => .inl ((D.so s,D.st s), single s)
    | .inr p => .inr (.inl ((D.go p.1,D.gt p.1), group p))
  inj' := by
    rintro (s|p) (t|r) he
    · exact congrArg Sum.inl (single.injective (Prod.mk.inj (Sum.inl.inj he)).2)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (group.injective (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).2)

def place (hs : ∀ p r j, group p j = group r j → D.same p.1 r.1) :
    Placement P D (Ground C B J X h) m where
  toSlots := slots Z P
  put := put D single group
  asingle _ := rfl
  agroup _ _ := rfl
  slice g t k r j x h₁ h₂ :=
    hs (g,t) (k,r) j (Eq.trans (show group (g,t) j = x from h₁) (Eq.symm h₂))

lemma order [Fintype C] [Fintype B] [Fintype J] [Fintype X] :
    Fintype.card (Ground C B J X h) =
      Fintype.card (Copies C B) * (2^h+(2^h)^Fintype.card J) + Fintype.card X := by
  simp only [Ground,Word,Address,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,mul_add,add_assoc]

end Geometry
end CriticalSets
