import CriticalSets.Decode
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

/-! One name has one set of coordinates. The three distinguished colours
are used for the switches between layers. -/
structure Target (C U : Type) where
  z : C
  i : C
  p : C
  pair : Bool ↪ C
  t : Flag U → C
  thin : Prop
  u : C
  v : C
  uv : u ≠ v
  uz : u ≠ z
  vz : v ≠ z

variable (P : Palette C J) (T : Target C U) (b : U)
def axis (c : C) : J := if T.thin then P.j₀ else P.axis T.z c
def idle (v : Flag U) := P.spare (T.t v) (T.t v)
def off (v : Flag U) := P.spare (idle P T v) (idle P T v)

def lit (T : Target C U) (c : C) (j a : Cell r) :=
  T.thin ∨ ((c = T.u → j ≤ a) ∧ (c = T.v → a ≤ j))

def rootList (T : Target C U) (c : C) (j : Cell r) :=
  ¬ T.thin ∧ ((c = T.u ∧ j.val ≠ 0) ∨ (c = T.v ∧ j.val ≠ r))

def signal (c : C) (w : Flag U) (j a : Cell r) (l : Address J h) (x : Word h) : C :=
  if w = .inl b then
    if lit T c j a ∧ x = l (axis P T c) then c else T.z
  else idle P T w

def live (c : C) (w : Flag U) := w = .inl b ∧ c ≠ T.z

def bright (c : C) (j a : Cell r) (l : Address J h) (y : Node h) :=
  lit T c j a ∧ Branch.onPath (l (axis P T c)) y

def node (c : C) (w : Flag U) (j a : Cell r) (l : Address J h) (y : Node h) : C :=
  if w = .inl b then if bright P T c j a l y then c else T.z else idle P T w

def fork (c : C) (w : Flag U) (j a : Cell r) (l : Address J h) (s : Fork h) : C :=
  if w = .inl b then
    if Branch.agrees (l (axis P T c)) s then
      if bright P T c j a l (Branch.prev s) then T.z else c
    else P.spare T.z c
  else off P T w

/- For the base-colour family the subdivisions use only a spare colour. -/
def sub (c : C) (w : Flag U) (j a : Cell r) (l : Address J h) (s : Fork h) :=
  if w = .inl b ∧ c = T.z then P.spare T.z c else fork P T b c w j a l s

lemma node_leaf (c : C) (w : Flag U) (j a : Cell r) (l : Address J h) (x : Word h) :
    node P T b c w j a l (Branch.leaf x) = signal P T b c w j a l x := by
  have he : Branch.onPath (l (axis P T c)) (Branch.leaf x) ↔ x = l (axis P T c) := Iff.rfl
  simp only [node,signal,bright,he]

lemma node_sub (c : C) (w : Flag U) (j a : Cell r) (l : Address J h) (y : Node h) (s : Fork h)
    (he : y = Branch.prev s ∨ y = Branch.next s) :
    node P T b c w j a l y ≠ sub P T b c w j a l s := by
  by_cases hw : w = .inl b
  · simp only [node,sub,fork,hw,ite_true,true_and]
    by_cases hc : c = T.z
    · simp [hc,Ne.symm (P.left T.z T.z)]
    rw [ite_eq_right hc]
    by_cases hm : Branch.agrees (l (axis P T c)) s
    · rw [ite_eq_left hm]
      have hb : bright P T c j a l y ↔ bright P T c j a l (Branch.prev s) := by
        rcases he with rfl|rfl
        · rfl
        exact and_congr_right' (Branch.matching_path _ _ hm)
      rw [hb]
      split <;> first | exact hc | exact Ne.symm hc
    · rw [ite_eq_right hm]
      split
      · exact (P.right _ _).symm
      · exact (P.left _ _).symm
  simp only [node,sub,fork,hw,false_and,ite_false]
  exact (P.left _ _).symm

def nlist (T : Target C U) (c : C) (j : Cell r) (y : Node h) (z : C) :=
  z = c ∨ (z = T.z ∧ (y.1.val ≠ 0 ∨ rootList T c j))

def flist (c : C) (s : Fork h) (d : Bool) (z : C) :=
  if c ≠ T.z ∧ d = s.2.1 then z = c ∨ z = T.z else z = P.spare T.z c

lemma node_ok (c : C) (j a : Cell r) (l : Address J h) (y : Node h) :
    nlist T c j y (node P T b c (.inl b) j a l y) := by
  simp only [node,ite_true,nlist]
  split
  · exact Or.inl rfl
  rename_i hd
  refine Or.inr ⟨rfl,or_iff_not_imp_left.mpr ?_⟩
  intro he
  have hh := not_ne_iff.mp he
  have hp : ¬lit T c j a := by
    intro hl
    apply hd
    exact ⟨hl,funext fun i => (Nat.not_lt_zero _ (hh ▸ i.isLt : i.val < 0)).elim⟩
  simp only [lit,not_or] at hp
  refine ⟨hp.1,?_⟩
  by_cases hu : c = T.u
  · subst c
    exact .inl ⟨rfl,fun e => hp.2 ⟨fun _ => by rw [Fin.le_def]; have := a.isLt; omega, fun h => (T.uv h).elim⟩⟩
  by_cases hv : c = T.v
  · exact .inr ⟨hv,fun e => hp.2 ⟨fun h => (hu h).elim, fun _ => by rw [Fin.le_def]; have := a.isLt; omega⟩⟩
  exact (hp.2 ⟨fun h => (hu h).elim,fun h => (hv h).elim⟩).elim

lemma sub_ok (c : C) (j a : Cell r) (l : Address J h) (s : Fork h) :
    flist P T c s (l (axis P T c) s.1) (sub P T b c (.inl b) j a l s) := by
  simp only [flist,sub,fork,Branch.agrees,true_and,ite_true]
  split_ifs <;> simp_all
  exact or_iff_not_imp_right.mpr fun h => fun e => (h e).elim

def root (h : ℕ) : Node h := ⟨0,fun _ => false⟩
lemma at_root (x : Word h) : Branch.atDepth x 0 = root h := by
  unfold Branch.atDepth root; congr 1
  exact funext fun i => Fin.elim0 i

lemma force_one (c : C) (j : Cell r) (l : Address J h) (f : Node h → C) (g : Fork h → C)
    (hn : ∀ y, nlist T c j y (f y)) (hf : ∀ s, flist P T c s (l (axis P T c) s.1) (g s))
    (he : ∀ y s, y = Branch.prev s ∨ y = Branch.next s → f y ≠ g s)
    (h0 : f (root h) = c) : f (Branch.leaf (l (axis P T c))) = c := by
  by_cases hc : c = T.z
  · exact (hn _).elim id fun e => e.1.trans hc.symm
  let x := l (axis P T c)
  have path (i : Cell h) : f (Branch.atDepth x i) = c := by
    induction i using Fin.induction with
    | zero => rw [at_root,h0]
    | succ i ih =>
      let s := Branch.route x i
      have hp := he (Branch.atDepth x i.castSucc) s (.inl rfl)
      have hs := he (Branch.atDepth x i.succ) s (.inr (Branch.route_next x i).symm)
      have hb := hf s
      rw [flist,ite_eq_left (show c ≠ T.z ∧ l (axis P T c) s.1 = s.2.1 from ⟨hc,rfl⟩)] at hb
      rw [ih] at hp
      exact (hn _).resolve_right fun e => hs (e.1.trans (hb.resolve_left hp.symm).symm)
  exact path (Fin.last h)

end CriticalSets.Rail
