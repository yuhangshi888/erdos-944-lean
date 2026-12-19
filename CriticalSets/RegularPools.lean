import CriticalSets.RegularBipartite
/-! Five reservoirs. These arguments use no construction-specific assumptions. -/
namespace CriticalSets.Regular
open Finset
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

lemma split_sum (r : X → ℕ) (t : ℕ) (ht : t ≤ ∑ x, r x) :
    ∃ l : X → ℕ, (∀ x, l x ≤ r x) ∧ ∑ x, l x = t := by
  let Z := Σ x, Fin (r x)
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show t ≤ #(univ : Finset Z) by
    simpa [Z,Fintype.card_sigma] using ht)
  let l := fun x => ∑ i : Fin (r x), if (⟨x,i⟩ : Z) ∈ S then 1 else (0:ℕ)
  refine ⟨l,fun x => ?_,?_⟩
  · unfold l
    simpa using (sum_le_sum (s := univ) (fun (i : Fin (r x)) _ =>
      show (if (⟨x,i⟩ : Z) ∈ S then 1 else (0:ℕ)) ≤ 1 by split <;> omega))
  · simpa [Z,l,hs] using (Fintype.sum_sigma
      (α := fun x => Fin (r x)) (fun a => if a ∈ S then 1 else (0:ℕ))).symm

structure RingEdges (Y : Type*) where
  f01 : Y → Finset Y
  f04 : Y → Finset Y
  f12 : Y → Finset Y
  f43 : Y → Finset Y
  f23 : Y → Finset Y

def RingEdges.Fills (F : RingEdges Y) (r : Y → ℕ) (H : ℕ) : Prop :=
  (∀ y, (F.f01 y).card + (F.f04 y).card = r y) ∧
  (∀ y, load F.f01 y + (F.f12 y).card = H) ∧
  (∀ y, load F.f12 y + (F.f23 y).card = H) ∧
  (∀ y, load F.f43 y + load F.f23 y = H) ∧
  (∀ y, load F.f04 y + (F.f43 y).card = H)

theorem fill_ring [Nonempty Y] (r : Y → ℕ) (H : ℕ)
    (hH : H ≤ Fintype.card Y) (hr : ∀ y, r y ≤ H) (he : Even (∑ y, r y)) :
    ∃ F : RingEdges Y, F.Fills r H := by
  obtain ⟨t,ht⟩ := he
  have hle : t ≤ ∑ y, r y := by omega
  obtain ⟨l,hl,hs⟩ := split_sum r t hle
  have hN : t ≤ Fintype.card Y * H := hle.trans (by
    simpa using (sum_le_sum (s := univ) (fun y _ => hr y)))
  obtain ⟨b,hb,hc,hd⟩ := balanced Y t H hN
  obtain ⟨f,hf,f'⟩ := realize l b (fun y => (hl y).trans ((hr y).trans hH)) hd (hs.trans hb.symm)
  obtain ⟨g,hg,g'⟩ := realize (fun y => r y - l y) b
    (fun y => le_trans (Nat.sub_le _ _) ((hr y).trans hH)) hd (by
      rw [sum_tsub_distrib _ (fun y _ => hl y),ht,hs,hb]; omega)
  let a := fun y => H - b y
  obtain ⟨u,hu,u'⟩ := realize a a (fun y => (Nat.sub_le _ _).trans hH)
    (fun y z => by have := hd z y; unfold a; omega) rfl
  obtain ⟨v,hv,v'⟩ := realize b b (fun y => (hc y).trans hH) hd rfl
  refine ⟨⟨f,g,u,u,v⟩,?_,?_,?_,?_,?_⟩ <;> intro y <;>
    simp only [hf,hg,f',g',hu,u',hv,v',a] <;> have := hc y <;> have := hl y <;> omega

noncomputable def width (p : X → I) (D : ℕ) (i : I) :=
  D + 2 * #{x | p x = i}

theorem reserve [Nonempty Y] (p : X → I) (r : X → ℕ) (D H : ℕ)
    (hD : 0 < D) (hH : D ≤ 2 * H) (hr : ∀ x, r x ≤ D)
    (hn : Fintype.card I * D + 2 * Fintype.card X ≤ Fintype.card Y) :
    ∃ A : X → Finset Y, (∀ x, (A x).card = r x) ∧ (∀ y, load A y ≤ H) ∧
      ∀ x z y, y ∈ A x → y ∈ A z → p x = p z := by
  let Z := fun i => Fin (width p D i)
  have hw : Fintype.card (Σ i, Z i) ≤ Fintype.card Y := by
    rw [Fintype.card_sigma]
    have heq : ∀ i, Fintype.card (Z i) = width p D i := fun _ => Fintype.card_fin _
    simp only [heq,width,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
      ← mul_sum]
    rw [sum_card_fiberwise_eq_card_filter univ univ p]
    simpa using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hw
  let row := fun i x => if p x = i then r x else 0
  have sub (i : I) : ∃ A : X → Finset (Z i), (∀ x, (A x).card = row i x) ∧
      ∀ y, load A y ≤ H := by
    have hi : Fintype.card (Z i) = width p D i := Fintype.card_fin _
    have hi' : Nonempty (Z i) := Fintype.card_pos_iff.mp (by rw [hi]; unfold width; omega)
    have hsize : ∑ x, row i x ≤ Fintype.card (Z i) * H := by
      rw [hi]; unfold row width
      rw [← sum_filter]
      calc
        _ ≤ ∑ _x ∈ univ.filter (fun x => p x = i), D := sum_le_sum (fun x _ => hr x)
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          nlinarith [Nat.mul_le_mul_left (#{x | p x = i}) hH]
    obtain ⟨c,hs,hc,hb⟩ := balanced (Z i) _ H hsize
    obtain ⟨A,hA,hB⟩ := realize (row i) c
      (fun x => by rw [hi]; unfold row width; have := hr x; split <;> omega) hb hs.symm
    exact ⟨A,hA,fun y => (hB y).le.trans (hc y)⟩
  choose A hA hB using sub
  let j := fun i => (⟨fun z => e ⟨i,z⟩,fun _ _ h => by simpa using e.injective h⟩ : Z i ↪ Y)
  let B := fun x => (A (p x) x).map (j (p x))
  have uniq (i k : I) (a : Z i) (b : Z k) (h : j i a = j k b) : i = k :=
    congrArg Sigma.fst (e.injective h)
  refine ⟨B,fun x => by simp [B,hA,row],?_,?_⟩
  · intro y
    by_cases hy : ∃ x, y ∈ B x
    · obtain ⟨x,hx⟩ := hy
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      refine le_trans ?_ (hB (p x) a)
      unfold load
      apply sum_le_sum
      intro z _
      split
      next hz =>
        obtain ⟨b,hb,h⟩ := mem_map.mp hz
        have eq := uniq _ _ _ _ h
        revert b
        rw [eq]
        intro b hb h
        obtain rfl := (j _).injective h
        simp [hb]
      next => exact Nat.zero_le _
    · push Not at hy
      simp [load,hy]
  · intro x z y hx hz
    obtain ⟨a,_,ha⟩ := mem_map.mp hx
    obtain ⟨b,_,hb⟩ := mem_map.mp hz
    exact uniq _ _ _ _ (ha.trans hb.symm)
end CriticalSets.Regular
