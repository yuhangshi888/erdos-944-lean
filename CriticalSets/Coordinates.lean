import CriticalSets.Packing
import CriticalSets.Network

/-! The position of an object in its batch is encoded by a binary word.
Trivial batches need zero bits. -/

noncomputable section
namespace CriticalSets.Network
open Fintype
open scoped Classical
variable {C B J : Type} {E h : ℕ}

def depth : Batch C B J E h → ℕ
  | .inl _ => 0
  | .inr (_,l) => l.1.val

def code : (g : GroupId C B J E h) → Word (depth (batch g))
  | .inl _ => fun _ => false
  | .inr (_, .inl y) => y.2
  | .inr (_, .inr s) => s.2.2

def encode (g : GroupId C B J E h) : Σ t : Batch C B J E h, Word (depth t) :=
  ⟨batch g, code g⟩

lemma encode_injective :
    Function.Injective (encode (C:=C) (B:=B) (J:=J) (E:=E) (h:=h)) := by
  rintro (p|⟨f,(⟨i,x⟩|⟨i,b,x⟩)⟩) (q|⟨g,(⟨j,y⟩|⟨j,c,y⟩)⟩) he
  all_goals obtain ⟨he,hc⟩ := Sigma.mk.inj he
  all_goals simp [batch, Branch.level] at he
  · rw [he]
  · obtain ⟨rfl,rfl⟩ := he
    have hxy : x = y := eq_of_heq hc
    rw [hxy]
  · obtain ⟨rfl,hij,rfl⟩ := he
    subst j
    have hxy : x = y := eq_of_heq hc
    rw [hxy]

variable [Fintype C] [Fintype B] [Fintype J]

set_option synthInstance.maxSize 1024

lemma batch_size (t : Batch C B J E h) :
    card {g // batch g = t} ≤ 2 ^ depth t := by
  let f : {g // batch g = t} → Word (depth t) :=
    fun g => g.property ▸ code g.val
  have he : ∀ g : {g // batch g = t}, encode g.val = ⟨t, f g⟩ := by
    rintro ⟨g,hg⟩; subst t; rfl
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply encode_injective
    rw [he,he,hxy]
  rw [← word_count]
  exact card_le_of_injective f hi

def span (d M : ℕ) (t : Batch C B J E h) := M * 2 ^ (depth t / d + 1)

lemma capacity (d M : ℕ) (hd : 0 < d) (t : Batch C B J E h) :
    card {g // batch g = t} * M^d ≤ (span d M t)^d := by
  rw [span,mul_pow,←pow_mul,mul_comm]
  refine Nat.mul_le_mul_left _ ((batch_size t).trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  have hdiv := Nat.mod_add_div (depth t) d
  have hmod := Nat.mod_lt (depth t) hd
  rw [Nat.mul_comm d] at hdiv
  omega

end CriticalSets.Network
