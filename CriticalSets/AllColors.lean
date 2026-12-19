import CriticalSets.Bridge
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

variable (P : Palette C J) (T : Target C U)

def leaf (c : C) (x : Word h) : Place C h := .inl (c,.inl (Branch.leaf x))

theorem every_color (l : Address J (h+1)) (f : Cell r → Place C h → C)
    (ha : ∀ j y, allowed P T j y (l (useJ P T y) (index y).1) (f j y))
    (he : ∀ j y k z, edge T j y k z → f j y ≠ f k z) :
    ∃ j, (T.thin → j = 0) ∧ ∀ c, f j (leaf c (fun i : Fin h => l (axis P T c) i.castSucc)) = c := by
  have hr (j c) : f j (head c h) = c ∨ (f j (head c h) = T.z ∧ rootList T c j) := by
    have hn : nlist T c j (root h) (f j (head c h)) := ha j (head c h)
    exact hn.imp_right fun e => ⟨e.1,e.2.resolve_left (fun h => h rfl)⟩
  suffices ∃ j, (T.thin → j = 0) ∧ ∀ c, f j (head c h) = c by
    obtain ⟨j,hj,hc⟩ := this
    refine ⟨j,hj,?_⟩
    intro c
    exact force_one P T c j (h:=h) (fun p i => l p i.castSucc)
      (fun n => f j (.inl (c,.inl n))) (fun s => f j (.inl (c,.inr s)))
      (fun n => ha j (.inl (c,.inl n))) (fun s => ha j (.inl (c,.inr s)))
      (fun n s h => he j _ j _ (show edge T j (.inl (c,.inl n)) j (.inl (c,.inr s))
        from ⟨rfl,rfl,h⟩)) (hc c)
  by_cases ht : T.thin
  · exact ⟨0,fun _ => rfl,fun c => (hr 0 c).resolve_right fun e => e.2.1 ht⟩
  let F := fun (c : C) (i : ℕ) => f (⟨min i r,by omega⟩ : Cell r) (head c h)
  have eq (c) (i : ℕ) (hi : i ≤ r) : F c i = f ⟨i,by omega⟩ (head c h) := by
    simp [F,min_eq_left hi]
  have hh (i : ℕ) (hi : i ≤ r) (c) : F c i = c ∨ F c i = T.z := by
    rw [eq c i hi]
    exact (hr _ _).imp_right And.left
  have hz : F T.u 0 = T.u := by
    rw [eq T.u 0 (by omega)]
    apply (hr _ _).resolve_right
    rintro ⟨_,_,(_|e)⟩
    · rename_i h; exact h.2 rfl
    · exact T.uv e.1
  have hv : F T.v r = T.v := by
    rw [eq T.v r le_rfl]
    exact (hr _ _).resolve_right fun e => e.2.2.elim (fun h => T.uv h.1.symm) (fun h => h.2 rfl)
  have path (i : ℕ) (hi : i < r) : Regular.Layer.step T.u T.v T.z (F T.v i) (F T.u (i+1)) := by
    rw [eq _ _ hi.le,eq _ _ hi]
    let j : Cell r := ⟨i,by omega⟩
    let k : Cell r := ⟨i+1,by omega⟩
    refine ⟨f j (.inr .x),f j (.inr .y),f j (.inr .z),Or.symm (ha j (.inr .x)),
      Or.symm (ha j (.inr .y)),Or.symm (ha j (.inr .z)),?_,?_,?_,?_⟩
    · exact he j (head T.v h) j (.inr .x) ⟨ht,rfl,rfl,rfl⟩
    · exact (he j (.inr .y) j (.inr .x) rfl).symm
    · exact he j (.inr .y) j (.inr .z) rfl
    · exact (he k (head T.u h) j (.inr .z) ⟨ht,rfl,rfl,rfl⟩).symm
  obtain ⟨i,hi,hu,hv'⟩ := Regular.Layer.collision T.u T.v T.z _ _ r hz hv
    (fun i h => hh i h T.u) (fun i h => hh i h T.v) path
  rw [eq _ _ hi] at hu hv'
  refine ⟨⟨i,by omega⟩,fun e => (ht e).elim,fun c => ?_⟩
  rcases hr (⟨i,by omega⟩ : Cell r) c with e|⟨_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact e
  · exact hu
  · exact hv'

end CriticalSets.Rail
