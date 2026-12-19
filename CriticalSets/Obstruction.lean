import CriticalSets.Old
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}
open Regular
variable {A : I C B n → Type} {S G E F : Type} [Fintype J] [Fintype C]
  {P : CriticalSets.Palette C J} {D : Plan C B}
  {M : Floor A J h r}
  {H : Circuit C (Label C B) B J S G E F n h R r}

namespace MapTo
variable (Q : MapTo M H s)
  (P : CriticalSets.Palette C J) (D : Plan C B) (hH : H.Sound D.toChart P)

open SimpleGraph
include hH
lemma only_pool {i j y z} (h : (Q.old P D hH).Adj (pool i j y) z) :
    ∃ p a, z = Q.many (H.emit p) a ∧ M.reach P D p (pool i j y) := by
  rcases h with h|h
  · have := (Go.src_core Q P D h).1; contradiction
  generalize he : pool i j y = x at h
  cases h with
  | gs => exact (Q.core_ne _ _ _ _ he.symm).elim
  | gg => exact (Q.core_ne _ _ _ _ he.symm).elim
  | out p a _ hp => exact ⟨p,a,rfl,he.symm ▸ hp⟩

lemma same_src {p a x}
    (h : (Q.old P D hH).Adj (Q.many (H.emit p) a) x)
    (ha : (loc x).2.1 = p.2.1+1) : loc x = src p := by
  have hn : ∀ i : Arm, i ≠ i+1 := by decide
  have hm : ∀ i : Arm, i ≠ i+1+1 := by decide
  have he : (loc (Q.many (H.emit p) a)).2.1 = p.2.1 := by
    rw [Q.loc_g]; exact (hH.port p).2.1
  generalize eq : Q.many (H.emit p) a = z at h he
  rcases h with h|h
  · cases h with
    | gs g b y e =>
      obtain ⟨eg,_⟩ := Prod.mk.inj (Sum.inr.inj (Q.put.injective eq))
      rw [Q.loc_s] at ha
      exact (hn _ ((hH.port p).2.1.symm.trans ((eg ▸ e.1 p eg.symm).trans ha))).elim
    | gg g b k t e =>
      rw [Q.loc_g] at ha he
      exact (hn _ (he.symm.trans (e.1.trans ha))).elim
    | out q b _ hp =>
      have hu := hH.eInj (Prod.mk.inj (Sum.inr.inj (Q.put.injective eq))).1
      exact hp.1.trans (congrArg src hu.symm)
  cases h with
  | gs => cases Q.put.injective eq
  | gg g b k t e =>
    rw [Q.loc_g] at ha he
    exact (hn _ (he.symm.trans (e.1.symm.trans ha))).elim
  | out q b _ hp =>
    have ht := Q.out_loc P D hH b hp
    rw [he,ha] at ht; exact (hm _ ht).elim

lemma pool_unique {i j y z} (hg : (Q.old P D hH).Adj (pool i j y) z)
    (a : Regular.Block (A i) (Tank J h r)) (ha : (Q.old P D hH).Adj ⟨i,a⟩ z) :
    part a = j := by
  obtain ⟨p,t,rfl,hp⟩ := Q.only_pool P D hH hg
  have hx := Q.same_src P D hH ha.symm (show (loc (pool i j y)).2.1 = p.2.1+1
    from congrArg (fun e => e.2.1) hp.1)
  have eq := hx.trans hp.1.symm
  rcases a with x|⟨k,x⟩ <;> simp [loc,pool] at eq
  exact eq.1

lemma apart : Regular.Apart (Q.old P D hH) := by
  rintro i (x|⟨k,x⟩) (y|⟨j,y⟩) z h hx hy
  · exact h rfl
  · exact h (Q.pool_unique P D hH hy _ hx)
  · exact h (Q.pool_unique P D hH hx _ hy).symm
  exact h (Q.pool_unique P D hH hy _ hx)

def half (a : Fin s) : Fin (2*s) := ⟨a.val,by omega⟩
def keep (g : G) : Fin s ↪ Room A J h r :=
  ⟨fun a => Q.many g (half a),fun _ _ he =>
    Fin.ext (congrArg (fun u : Fin (2*s) => u.val) (Prod.mk.inj (Sum.inr.inj (Q.put.injective he))).2)⟩

theorem force (q : ℕ) (e : Fin q ≃ C) : Regular.Forces (Q.old P D hH) q s Q.keep := by
  intro f t
  let a := fun g => Q.keep g (t g)
  by_contra! bad
  have ok (g : G) (y) (h : (Q.old P D hH).Adj (a g) y) : e (f (a g)) ≠ e (f y) := by
    apply e.injective.ne
    exact bad g y (fun k he => Q.block P D hH h (by
      rw [← he]
      exact (Q.place (.inr (g,half (t g)))).trans (Q.place (.inr (g,half k))).symm)) h
  obtain ⟨π,c,i,u,j,l,ht,hc⟩ := hH.force (fun x => e (f (Q.one x))) (fun g => e (f (a g)))
    (fun g x h => ok g _ (Or.inl (.gs _ _ _ h))) (fun g k h => ok g _ (Or.inl (.gg _ _ _ _ h)))
  obtain ⟨x,hx⟩ := M.full P D c i u j ht l
  let z := π (e (f x))
  let p := (c,i,u,j,z,l (axis P (D.target u) z))
  exact ok (H.emit p) x (Or.inl (.out p _ _ (hx z) (fun _ => (t _).isLt))) (π.injective (hc z))

def bundle (v : Room A J h r) : Fin s → Sym2 (Room A J h r) :=
  fun a => s(Q.keep (H.emit (fatal P D M v)) a, v)

def marks (v : Room A J h r) := Finset.univ.image (Q.bundle P D v)
lemma marks_adj (v) : (↑(Q.marks P D v) : Set _) ⊆ (Q.old P D hH).edgeSet := by
  rintro x hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact show (Q.old P D hH).Adj _ _ from
    Or.inl (.out _ _ _ (fatal_reach P D _) (fun _ => a.isLt))

omit hH in
lemma marks_card (v) : (Q.marks P D v).card = s := by
  have hi : Function.Injective (Q.bundle P D v) := by
    intro a b h
    rcases Sym2.eq_iff.mp h with e|e
    · exact (Q.keep _).injective e.1
    exact (Q.keep _).injective (e.1.trans e.2)
  rw [marks,Finset.card_image_of_injective _ hi,Finset.card_univ,card_fin]

lemma mark_ok (v) (hv : inGrid (loc v).2.2) (b x y) (h : (Q.old P D hH).Adj x y)
    (he : Q.color P D hH v b x = Q.color P D hH v b y) : s(x,y) ∈ Q.marks P D v := by
  have ok {u z} (e : Q.Go P D u z) (h : Q.color P D hH v b u = Q.color P D hH v b z) :
      s(u,z) ∈ Q.marks P D v := by
    obtain ⟨rfl,a,rfl,ht⟩ := Q.upper P D hH v b e h
    exact Finset.mem_image.mpr ⟨⟨a.val,ht hv⟩,Finset.mem_univ _,rfl⟩
  rcases h with e|e
  · exact ok e he
  rw [Sym2.eq_swap]; exact ok e he.symm
end MapTo
end CriticalSets.Rail
