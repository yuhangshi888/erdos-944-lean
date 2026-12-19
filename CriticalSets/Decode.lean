import CriticalSets.Relay
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

def test {A : Type} (i : Arm) (g : Flag U → Bool → A) (f : A → C) (z : C) : Key C U :=
  (i,(),Sum.elim (fun p => f (g p.1 p.2)) (fun _ => z))

lemma test_eq {A : Type} (i j : Arm) (g : Flag U → Bool → A) (f : A → C) (z : C)
    (u : Flag U) (b : Unit → Bool) :
    Ctrl.read (test i g f z) j u b = if i = j then f (g u (b ())) else z := by
  by_cases e : i = j <;> simp [Ctrl.read,Ctrl.mode,test,e]

variable [Fintype C] [Fintype U] (hq : 3 ≤ card C)
    {f : Post U J n h R → Key C U → C} (hf : Respect f)
include hf hq

lemma consistency (p t : Post U J n h R) (hp : near p t)
    {π τ : Equiv.Perm C} {a b : Arm} {u v : Flag U} {d e : Unit → Bool}
    (hx : ∀ x, π (f p x) = Ctrl.read x a u d)
    (hy : ∀ y, τ (f t y) = Ctrl.read y b v e) :
    π = τ ∧ a = b ∧ ∀ (A : Type) (l m : Flag U → Bool → A),
      (∀ w : Input U J n h, l (flag w.c p.1 w.u) (digit w p) =
        m (flag w.c t.1 w.u) (digit w t)) → l u (d ()) = m v (e ()) := by
  have tied (x y) (he : ∀ w, read w p x = read w t y) : f p x = f t y :=
    equal_read hf hq ⟨hp,he⟩
  have hπ : π = τ := by
    suffices π.symm = τ.symm from congrArg Equiv.symm this
    apply Equiv.ext
    intro z
    let x : Key C U := (0,(),fun _ => z)
    have h := hx x
    have k := hy x
    change π (f p x) = z at h
    change τ (f t x) = z at k
    rw [← π.eq_symm_apply.mpr h,← τ.eq_symm_apply.mpr k]
    exact tied x x (fun _ => rfl)
  subst τ
  obtain ⟨z⟩ : Nonempty C := card_pos_iff.mp (by omega)
  obtain ⟨y,hyz,_⟩ := other_two hq z z
  have ha : a = b := by
    by_contra hn
    let x : Key C U := test a (fun _ _ => ()) (fun _ => y) z
    have h := hx x
    rw [tied x x (by intro w; simp only [x,read,test_eq]),hy] at h
    simp [x,test_eq,hn,Ne.symm hyz] at h
  subst b
  refine ⟨rfl,rfl,?_⟩
  intro A l m eq
  by_contra hn
  let k := fun x => if x = l u (d ()) then z else y
  have h := hx (test a l k z)
  rw [tied _ (test a m k z) (by intro w; simp only [read,test_eq,eq]),hy] at h
  simp [test_eq,k,Ne.symm hn,hyz] at h

omit hf hq in
def base (h R : ℕ) : Bank h R := ⟨0,0⟩

theorem decode (u₀ : U) (j₀ : J) :
    ∃ (π : Equiv.Perm C) (a : Arm) (c : Cell n) (u : U) (l : Address J (h+1)),
      ∀ (i : Cell h) (k : Width R i.val) (j : J) (x : Key C U),
        π (f (c,⟨i,k⟩,u,j) x) = Ctrl.read x a (.inl u) (fun _ => l j i) := by
  choose π a v d H using fun p => Ctrl.decode hq (f p) (fun x y => hf p p x y y (here p y))
  have sync := fun p t e => consistency hq hf p t e (H p) (H t)
  let root := fun c : Cell n => (c,base h R,u₀,j₀)
  obtain ⟨c,u,hu⟩ := switch (f:=fun c => v (root c)) (by
    intro c
    exact ((sync (root c) (root (advance c)) (.inr ⟨rfl,rfl⟩)).2.2 Bool
      (fun v _ => flip c (last v)) (fun v _ => first v)
      (fun w => (seam w.c c w.u).symm)).symm)
  let loc := fun (i : Cell h) (k : Width R i.val) (j : J) =>
    (c,(⟨i,k⟩ : Bank h R),u,j)
  let l : Address J (h+1) := fun j i => d (loc i 0 j) ()
  let T := fun p => (π p, a p, v p)
  have link (b b' : Bank h R) (x y : U × J) (hn : near (c,b,x) (c,b',y)) :
      T (c,b,x) = T (c,b',y) := by
    obtain ⟨e₁,e₂,e₃⟩ := sync _ _ hn
    exact Prod.ext e₁ (Prod.ext e₂ (e₃ (Flag U) (fun v _ => v) (fun v _ => v) (fun _ => rfl)))
  have spine (i : Cell h) : T (root c) = T (c,⟨i,0⟩,u₀,j₀) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (link _ _ _ _ (.inl ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩))
  have row (i : Cell h) (j : J) (k : Width R i.val) :
      T (root c) = T (loc i k j) ∧ d (loc i k j) () = l j i := by
    induction k using Fin.induction with
    | zero => exact ⟨(spine i).trans (link _ _ _ _ (.inl ⟨rfl,.inl rfl⟩)),rfl⟩
    | succ k ih =>
      have e : near (loc i k.castSucc j) (loc i k.succ j) := .inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
      exact ⟨ih.1.trans (link _ _ _ _ e), ((sync _ _ e).2.2 Bool
        (fun _ b => b) (fun _ b => b) (fun _ => rfl)).symm.trans ih.2⟩
  refine ⟨π (root c),a (root c),c,u,l,?_⟩
  intro i k j x
  obtain ⟨e,hb⟩ := row i j k
  obtain ⟨e₁,e'⟩ := Prod.mk.inj e
  obtain ⟨e₂,e₃⟩ := Prod.mk.inj e'
  change π (root c) (f (loc i k j) x) = _
  rw [e₁,H,← e₂,← e₃,hu]
  exact congrArg (Ctrl.read x _ _) (funext fun _ => hb)

end CriticalSets.Rail
