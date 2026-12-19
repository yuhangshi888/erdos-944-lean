import CriticalSets.Synchronized
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

open Regular
abbrev Base (C B : Type) := Tag C B × Option Bool
abbrev Label (C B : Type) := Base C B × Option (Fin 5 × Fin 4)
abbrev I (C B : Type) (n : ℕ) := Cell n × Arm × Base C B
abbrev Tank (J : Type) (h r : ℕ) := Fin 4 × Cell r × Address J h
abbrev Tanks (C B J : Type) (n h r : ℕ) (_ : I C B n) := Tank J h r
abbrev Room (A : I C B n → Type) (J : Type) (h r : ℕ) := Space A (Tanks C B J n h r)
abbrev SiteId (C B : Type) (n : ℕ) := Cell n × Arm × Label C B
def main (t : Base C B) : Label C B := (t,none)
def pond (t : Base C B) (j : Fin 5) (d : Fin 4) : Label C B := (t,some (j,d))
def homeS (c : Cell n) (a : Arm) (t : Tag C B) : I C B n := (c,a,t,none)
def homeG (c : Cell n) (a : Arm) (t : Tag C B) : I C B n := (c,a,t,some false)

abbrev Domain (C B : Type) := Chart C (Label C B) B
def inLine (u : Label C B) := u.1.2 = none ∧ u.2 = none
def inGrid (u : Label C B) := u.1.2 = some false ∧ u.2 = none

structure Plan (C B : Type) extends Chart C (Label C B) B where
  ls : ∀ t, line t = main (t,none)
  gs : ∀ t, grid t = main (t,some false)
  thin : ∀ u, (target u).thin ↔ inLine u
  cycle : ∀ t (a b : Fin 5) d e f, Next a b →
    (target (pond t a d)).t f ≠ (target (pond t b e)).t f
  between : ∀ t d f, (target (main t)).t f ≠ (target (pond t 0 d)).t f
  cycleI : ∀ t (a b : Fin 5) d e, Next a b →
    (target (pond t a d)).i ≠ (target (pond t b e)).i
  betweenI : ∀ t d, (target (main t)).i ≠ (target (pond t 0 d)).i
  free : ∀ t (a b : Fin 5) d e, Next a b →
    (target (pond t b e)).t (.inl (pond t a d)) = (target (pond t a d)).z
  zMain : ∀ t d, (target (pond t 0 d)).t (.inl (main t)) = (target (main t)).z
  zPond : ∀ t d, (target (main t)).t (.inl (pond t 0 d)) = (target (pond t 0 d)).z
  active : Base C B → Fin 5 → Bool → C
  active0 : ∀ t b, active t 0 b = (target (main t)).pair b
  activeProper : ∀ t a b x y, Next a b → active t a x ≠ active t b y
  avoid : ∀ t a d x, active t a x ≠ (target (pond t a d)).pair false
  pre : Base C B → Fin 5 → C
  pre0 : ∀ t, pre t 0 = (target (main t)).p
  preProper : ∀ t a b, Next a b → pre t a ≠ pre t b
  preAvoid : ∀ t a d, pre t a ≠ (target (pond t a d)).p

variable {A : I C B n → Type} {V : Type}
def loc (x : Room A J h r) : SiteId C B n :=
  (x.1.1,x.1.2.1,x.1.2.2,Sum.elim (fun _ => none) (fun p => some (p.1,p.2.1)) x.2)
def src (p : Port C (Label C B) n h r) : SiteId C B n :=
  (p.1,p.2.1+1,p.2.2.1)
def dest (i : SiteId C B n) (l : Cell r) (c : C) (x : Word h) :
    Port C (Label C B) n h r := (i.1,i.2.1-1,i.2.2,l,c,x)

lemma src_dest (i : SiteId C B n) (l : Cell r) (c : C) (x : Word h) :
    src (dest i l c x) = i := by simp [src,dest]
lemma dest_src (p : Port C (Label C B) n h r) :
    dest (src p) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = p := by simp [src,dest]
lemma loc_self (x : Room A J h r) :
    ((loc x).1,(loc x).2.1,(loc x).2.2.1) = x.1 := rfl

def Count {V : Type} (p : V → Prop) (n : ℕ) : Prop :=
  ∃ t : Finset V, t.card ≤ n ∧ ∀ x, p x → x ∈ t

structure Tiles (J V : Type) [Fintype J] (h r : ℕ) (line grid : Prop) where
  layer : V → Cell r
  home : V → Address J h
  hit : V → J → Word h → Prop
  inside : ∀ v j, hit v j (home v j)
  full : ∀ k, (line → k = 0) → ∀ l : Address J h,
    ∃ v, layer v = k ∧ ∀ j, hit v j (l j) ∨ line
  narrow : line → ∀ x : Word h, ∃ v, layer v = 0 ∧ ∀ j, hit v j x
  unique : line → ∀ v w j x, hit v j x → hit w j x → v = w
  single : line ∨ grid → ∀ v j x, hit v j x → home v j = x
  apart : ∀ v w, layer v = layer w → v ≠ w → ∃ j, ¬hit w j (home v j)
  few : ∀ v j, Count (hit v j) 2
  cap : ∀ k j x, Count (fun v => layer v = k ∧ hit v j x) ((2^h)^(Fintype.card J-1))

structure Floor (A : I C B n → Type) (J : Type) [Fintype J] (h r : ℕ) where
  tiles : ∀ i, Tiles J (A i) h r (i.2.2.2 = none) (i.2.2.2 = some false)
  line : ∀ c a t, Word h ↪ A (homeS c a t)
  grid : ∀ c a t, (Cell r × Address J h) ≃ A (homeG c a t)
  gpos : ∀ c a t p, (tiles (homeG c a t)).layer (grid c a t p) = p.1 ∧
    (tiles (homeG c a t)).home (grid c a t p) = p.2

variable [Fintype J]
namespace Floor
variable (M : Floor A J h r) (P : CriticalSets.Palette C J) (D : Plan C B)

def layer (x : Room A J h r) : Cell r :=
  Sum.elim (M.tiles x.1).layer (fun p => p.2.2.1) x.2
def home (x : Room A J h r) : Address J h :=
  Sum.elim (M.tiles x.1).home (fun p => p.2.2.2) x.2
def hit (x : Room A J h r) (j : J) (w : Word h) :=
  Sum.elim (fun v => (M.tiles x.1).hit v j w) (fun p => p.2.2.2 j = w) x.2

def reach (p : Port C (Label C B) n h r) (x : Room A J h r) :=
  loc x = src p ∧ M.layer x = p.2.2.2.1 ∧
    M.hit x (axis P (D.target p.2.2.1) p.2.2.2.2.1) p.2.2.2.2.2

lemma inside (x : Room A J h r) (j : J) : M.hit x j (M.home x j) := by
  rcases x with ⟨i,v|p⟩
  · exact (M.tiles i).inside v j
  · rfl

lemma full (c : Cell n) (a : Arm) (u : Label C B) (k : Cell r) (hk : (D.target u).thin → k = 0)
    (l : Address J h) : ∃ x, ∀ z, M.reach P D (c,a,u,k,z,l (axis P (D.target u) z)) x := by
  rcases u with ⟨t,_|⟨j,d⟩⟩
  · let i : I C B n := (c,a+1,t)
    by_cases ht : t.2 = none
    · have he := (D.thin (main t)).mpr ⟨ht,rfl⟩
      obtain rfl := hk he
      obtain ⟨v,hv,hs⟩ := (M.tiles i).narrow ht (l P.j₀)
      refine ⟨core i v,fun z => ⟨rfl,hv,?_⟩⟩
      simp only [axis,show (D.target (t,none)).thin from he,ite_true]
      exact hs _
    have hn : ¬ (D.target (t,none)).thin := fun e => ht ((D.thin _).mp e).1
    obtain ⟨v,hv,hs⟩ := (M.tiles i).full k (fun e => (ht e).elim) l
    exact ⟨core i v,fun z => ⟨rfl,hv,(hs _).resolve_right ht⟩⟩
  exact ⟨pool (c,a+1,t) j (d,k,l),fun _ => ⟨rfl,rfl,rfl⟩⟩

lemma narrow {x y : Room A J h r} (he : loc x = loc y)
    (ht : (D.target (loc x).2.2).thin) {j : J} {v : Word h} (hx : M.hit x j v)
    (hy : M.hit y j v) : x = y := by
  have hi : x.1 = y.1 := congrArg (fun p => (p.1,p.2.1,p.2.2.1)) he
  rcases x with ⟨i,x|x⟩ <;> rcases y with ⟨l,y|y⟩ <;> cases hi <;>
    simp [D.thin,inLine,loc] at ht he
  exact congrArg (core i) ((M.tiles i).unique ht _ _ _ _ hx hy)

lemma apart {x y : Room A J h r} (he : loc x = loc y)
    (hl : M.layer x = M.layer y) (hn : x ≠ y) :
    ∃ j, ¬M.hit y j (M.home x j) := by
  have hi : x.1 = y.1 := congrArg (fun p => (p.1,p.2.1,p.2.2.1)) he
  rcases x with ⟨i,x|⟨u,d,k,l⟩⟩ <;> rcases y with ⟨b,y|⟨v,e,o,m⟩⟩ <;> cases hi <;>
    simp [loc] at he
  · exact (M.tiles i).apart x y hl (fun h => hn (by rw [h]))
  obtain ⟨rfl,rfl⟩ := he
  change k = o at hl; subst o
  by_contra! hh
  have hm : m = l := funext fun j => hh j
  exact hn (by rw [hm])

end Floor
end CriticalSets.Rail
