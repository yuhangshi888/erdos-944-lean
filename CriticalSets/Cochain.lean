import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-! Elementary simplicial identities over the field of two elements.
We represent an ordered simplex by a list, with repeated vertices allowed. -/
namespace CriticalSets.Cube
abbrev K := ZMod 2
abbrev Co (V : Type*) := List V → K
open scoped Classical

variable {V W : Type*}

lemma dbl (x : K) : x + x = 0 := by
  exact (by decide : ∀ y : ZMod 2, y + y = 0) x

/-- The sum of a cochain over the facets. -/
def D : Co V → Co V
  | _, [] => 0
  | f, x::l => f l + D (fun s => f (x::s)) l

lemma D_zero : D (0 : Co V) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l h =>
    change 0 + D 0 l = 0
    rw [h, zero_add]; rfl

lemma D_add (f g : Co V) : D (f+g) = D f + D g := by
  funext l
  induction l generalizing f g with
  | nil => simp [D]
  | cons x l ih =>
    change (f l+g l) + D ((fun s => f (x::s)) + (fun s => g (x::s)) : Co V) l = _
    rw [ih]
    simp only [Pi.add_apply, D]
    abel

lemma D_congr {f g : Co V} {l : List V}
    (h : ∀ s : List V, (∀ x ∈ s, x ∈ l) → f s = g s) : D f l = D g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [D, D, h l (fun _ hx => List.mem_cons_of_mem _ hx)]
    congr 1
    apply ih
    intro s hs
    apply h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs _ ht)

lemma D_D (f : Co V) : D (D f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have a : (fun t => D f (x::t)) = f + D (fun s => f (x::s)) := by
      funext; rw [D]; rfl
    rw [D, a, D_add, Pi.add_apply, ih]
    change D f l + (D f l + 0) = 0
    rw [add_zero, dbl]

def pull (u : V → W) (f : Co W) : Co V := fun l => f (l.map u)

lemma pull_D (u : V → W) (f : Co W) : pull u (D f) = D (pull u f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [pull, List.map_cons, D] at ih ⊢
    rw [ih (fun s => f (u x::s))]; rfl

lemma pull_add (u : V → W) (f g : Co W) : pull u (f+g) = pull u f + pull u g := rfl

/-- Prism between the two maps u and v. -/
def prism (u v : V → W) : Co W → Co V
  | _, [] => 0
  | f, x::l => f (u x :: v x :: l.map v) + prism u v (fun s => f (u x::s)) l

lemma prism_add (u v : V → W) (f g : Co W) :
    prism u v (f+g) = prism u v f + prism u v g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    change (f _+g _) + prism u v ((fun s => f (u x::s)) + (fun s => g (u x::s)) : Co W) l = _
    rw [ih]
    simp only [Pi.add_apply, prism]
    abel

lemma prism_D (u v : V → W) (f : Co W) :
    prism u v (D f) = pull u f + pull v f + D (prism u v f) := by
  funext l
  induction l generalizing f with
  | nil =>
    change 0 = (f [] + f []) + 0
    simp [dbl]
  | cons x l ih =>
    have a : (fun t => D f (u x::t)) = f + D (fun s => f (u x::s)) := by
      funext; rw [D]; rfl
    have b : (fun t => prism u v f (x::t)) =
        pull v (fun s => f (u x::v x::s)) + prism u v (fun s => f (u x::s)) := by
      funext; rw [prism]; rfl
    rw [prism, D, a, prism_add, Pi.add_apply, ih]
    simp only [Pi.add_apply, D, b, D_add, ← pull_D, pull, List.map_cons]
    abel_nf
    simp only [two_smul, dbl, zero_add]

def SymmCo (f : Co V) : Prop := ∀ ⦃l s⦄, List.Perm l s → f l = f s

lemma SymmCo.D {f : Co V} (h : SymmCo f) : SymmCo (Cube.D f) := by
  intro l s p
  induction p generalizing f with
  | nil => rfl
  | cons x p ih =>
    rw [Cube.D, Cube.D, h p, ih (f := fun l => f (x::l)) (fun _ _ e => h (e.cons _))]
  | swap x y l =>
    simp only [Cube.D]
    have he : (fun s => f (y::x::s)) = (fun s => f (x::y::s)) := by
      funext; exact h (List.Perm.swap _ _ _)
    rw [he]
    abel
  | trans _ _ ih ig => exact (ih h).trans (ig h)

def Alternating (f : Co V) : Prop := ∀ l : List V, ¬l.Nodup → f l = 0

lemma Alternating.D {f : Co V} (hf : Alternating f) (hp : SymmCo f) :
    Alternating (Cube.D f) := by
  intro l hn
  induction l generalizing f with
  | nil => exact (hn List.nodup_nil).elim
  | cons x l ih =>
    by_cases h : x ∈ l
    · rw [hp.D ((List.perm_cons_erase h).cons x), Cube.D, Cube.D]
      have he : (fun s => f (x::x::s)) = (0 : Co V) := by
        funext s; apply hf; simp
      rw [he, D_zero, Pi.zero_apply, add_zero, dbl]
    · have h' : ¬l.Nodup := by simpa [List.nodup_cons, h] using hn
      rw [Cube.D, hf l h', zero_add]
      apply ih _ _ h'
      · exact fun s hs => hf _ (fun hnd => hs (List.nodup_cons.mp hnd).2)
      · exact fun _ _ perm => hp (perm.cons x)


def NearList (R : V → V → Prop) (l : List V) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, R x y

lemma NearList.sub {R : V → V → Prop} {l m : List V} (h : NearList R l)
    (h₀ : ∀ x ∈ m, x ∈ l) : NearList R m :=
  fun x hx y hy => h x (h₀ x hx) y (h₀ y hy)

lemma NearList.map {R : V → V → Prop} {S : W → W → Prop} {l : List V}
    (h : NearList R l) {f : V → W} (hf : ∀ x y, R x y → S (f x) (f y)) :
    NearList S (l.map f) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact hf a b (h a ha b hb)

/-- The prism uses only the two images of the simplex. -/
lemma prism_local (u v : V → W) (l : List V) {f g : Co W}
    (h : ∀ s : List W, s.length = l.length+1 →
     (∀ y ∈ s, ∃ x ∈ l, y = u x ∨ y = v x) → f s = g s) :
    prism u v f l = prism u v g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [prism, prism]
    congr 1
    · apply h
      · simp
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x,List.mem_cons_self,Or.inl rfl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x,List.mem_cons_self,Or.inr rfl⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact ⟨b,List.mem_cons_of_mem _ hb,Or.inr rfl⟩
    · apply ih
      intro s hs hh
      apply h
      · simp [hs]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x,List.mem_cons_self,Or.inl rfl⟩
      obtain ⟨b,hb,he⟩ := hh _ hy
      exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

end CriticalSets.Cube
