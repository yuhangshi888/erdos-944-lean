import CriticalSets.Parity
noncomputable section
namespace CriticalSets.Rail
open Fintype
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {U J C X B : Type} {n h R r s : ℕ}

namespace Count
variable {V W : Type} {p q : V → Prop} {m k : ℕ}
lemma weaken (hp : Count p m) (hk : m ≤ k) : Count p k :=
  hp.imp fun _ h => ⟨h.1.trans hk,h.2⟩
lemma sub (hp : Count p m) (h : ∀ x, q x → p x) : Count q m :=
  hp.imp fun _ e => ⟨e.1,fun x hx => e.2 _ (h x hx)⟩
lemma map (hp : Count p m) (f : V → W) {t : W → Prop}
    (h : ∀ y, t y → ∃ x, p x ∧ f x = y) : Count t m := by
  obtain ⟨u,hu,he⟩ := hp
  refine ⟨u.image f,Finset.card_image_le.trans hu,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h y hy
  exact Finset.mem_image_of_mem _ (he x hx)

lemma all (V : Type) [Fintype V] : Count (fun _ : V => True) (card V) :=
  ⟨Finset.univ,by simp,fun _ _ => Finset.mem_univ _⟩

lemma add (hp : Count p m) (hq : Count q k) : Count (fun x => p x ∨ q x) (m+k) := by
  obtain ⟨u,hu,he⟩ := hp
  obtain ⟨v,hv,hf⟩ := hq
  exact ⟨u ∪ v,(Finset.card_union_le _ _).trans (Nat.add_le_add hu hv),fun x h =>
    Finset.mem_union.mpr (h.imp (he x) (hf x))⟩

lemma unique (h : ∀ x y, p x → p y → x = y) : Count p 1 := by
  by_cases he : ∃ x, p x
  · obtain ⟨x,hx⟩ := he
    exact ⟨{x},by simp,fun y hy => Finset.mem_singleton.mpr (h _ _ hy hx)⟩
  exact ⟨∅,by simp,fun y hy => (he ⟨y,hy⟩).elim⟩

lemma prod {t : W → Prop} (hp : Count p m) (ht : Count t k) :
    Count (fun x : V × W => p x.1 ∧ t x.2) (m*k) := by
  obtain ⟨u,hu,he⟩ := hp
  obtain ⟨v,hv,hf⟩ := ht
  exact ⟨u ×ˢ v,by rw [Finset.card_product]; exact Nat.mul_le_mul hu hv,
    fun _ h => Finset.mem_product.mpr ⟨he _ h.1,hf _ h.2⟩⟩

lemma bind (hp : Count p m) {t : W → Prop} (f : V → W → Prop)
    (hf : ∀ x, p x → Count (f x) k)
    (h : ∀ y, t y → ∃ x, p x ∧ f x y) : Count t (m*k) := by
  obtain ⟨u,hu,he⟩ := hp
  have hs (x : V) : ∃ v : Finset W, v.card ≤ k ∧ (p x → ∀ y, f x y → y ∈ v) := by
    by_cases e : p x
    · obtain ⟨v,hv,hf⟩ := hf x e; exact ⟨v,hv,fun _ => hf⟩
    exact ⟨∅,by simp,fun hp => (e hp).elim⟩
  choose v hv hf using hs
  refine ⟨u.biUnion v,Finset.card_biUnion_le.trans ?_,?_⟩
  · apply (Finset.sum_le_sum (s:=u) (fun x _ => hv x)).trans
    rw [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hu
  intro y hy
  obtain ⟨x,hx,e⟩ := h y hy
  exact Finset.mem_biUnion.mpr ⟨x,he x hx,hf _ hx y e⟩

lemma pull {t : W → Prop} (ht : Count t m) (f : V → W)
    (h : ∀ v, p v → t (f v))
    (hi : ∀ v w, p v → p w → f v = f w → v = w) : Count p m := by
  refine (ht.bind (fun x v => p v ∧ f v = x) (k:=1) (fun x _ =>
    unique fun a b ha hb => hi _ _ ha.1 hb.1 (ha.2.trans hb.2.symm))
    (t:=p) (fun v hv => ⟨f v,h _ hv,hv,rfl⟩)).weaken (by omega)

end Count

lemma near_count (k : ℕ) : Count (short k) 3 := by
  refine ⟨{k-1,k,k+1},?_,?_⟩
  · have := Finset.card_insert_le (k-1) ({k,k+1} : Finset ℕ)
    have := Finset.card_insert_le k ({k+1} : Finset ℕ)
    rw [Finset.card_singleton] at this
    omega
  intro t ht; simp; unfold short at ht; omega

lemma around (x : Bank h R) :
    Count (fun y : Bank h R => short x.1.val y.1.val ∧ short x.2.val y.2.val) 9 :=
  ((near_count x.1.val).prod (near_count x.2.val)).pull (fun y => (y.1.val,y.2.val))
    (fun _ h => h) (fun _ _ _ _ e => bank_ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)

lemma advance_inj : Function.Injective (advance (n:=n)) := by
  intro a b h
  unfold advance at h
  apply Fin.ext
  split_ifs at h <;> have := congrArg Fin.val h <;> simp only [Fin.val_zero] at this <;> omega

lemma localF (c : Cell n) (x : Bank h R) :
    Count (fun y : Cell n × Bank h R => localTo c y.1 x y.2) 10 := by
  have e : Count (fun d => c = d) 1 := Count.unique (fun _ _ h k => h.symm.trans k)
  exact ((e.prod (around x)).add (Count.unique (p:=fun y : Cell n × Bank h R =>
    advance c = y.1 ∧ x = y.2) (fun _ _ h k =>
      Prod.ext (h.1.symm.trans k.1) (h.2.symm.trans k.2))))

lemma localB (c : Cell n) (x : Bank h R) :
    Count (fun y : Cell n × Bank h R => localTo y.1 c y.2 x) 10 := by
  have e : Count (fun d => d = c) 1 := Count.unique (fun _ _ h k => h.trans k.symm)
  apply ((e.prod (around x)).add (Count.unique (p:=fun y : Cell n × Bank h R =>
    advance y.1 = c ∧ y.2 = x) (fun _ _ h k =>
      Prod.ext (advance_inj (h.1.trans k.1.symm)) (h.2.trans k.2.symm)))).sub
  exact fun _ h => h.imp_left fun e => ⟨e.1,e.2.1.symm,e.2.2.symm⟩

lemma fiber (hR : 0 < R) (b : Bank h R) :
    Count (fun x : Node h => compress R x = b) R := by
  let code (x : Node h) := (Fintype.equivFinOfCardEq (word_count x.1.val) x.2).val
  refine ((Count.all (Fin R)).pull (p:=fun x : Node h => compress R x = b)
    (fun x => ⟨code x % R,Nat.mod_lt _ hR⟩) (fun _ _ => trivial) ?_).weaken (card_fin R).le
  rintro ⟨i,x⟩ ⟨j,y⟩ hx hy e
  obtain rfl : i = j := congrArg Sigma.fst (hx.trans hy.symm)
  have hd : code ⟨i,x⟩ / R = code ⟨i,y⟩ / R :=
    congrArg (fun u : Bank h R => u.2.val) (hx.trans hy.symm)
  have hm : code ⟨i,x⟩ % R = code ⟨i,y⟩ % R := congrArg Fin.val e
  have h := Nat.div_add_mod (code ⟨i,x⟩) R
  rw [hd,hm,Nat.div_add_mod] at h
  rw [show x = y from (Fintype.equivFinOfCardEq (word_count i.val)).injective (Fin.ext h.symm)]

lemma close_count (x : Node h) : Count (close x) 4 := by
  have e : Count (fun y => x = y) 1 := Count.unique (fun _ _ h k => h.symm.trans k)
  have a : Count (fun s : Fork h => x = Branch.prev s) 2 := by
    refine ((Count.all Bool).pull (p:=fun s : Fork h => x = Branch.prev s)
      (fun s => s.2.1) (fun _ _ => trivial) ?_).weaken card_bool.le
    rintro ⟨i,b,y⟩ ⟨j,d,z⟩ hy hz he
    have eq := hy.symm.trans hz
    simp [Branch.prev] at eq
    obtain ⟨rfl,hs⟩ := eq
    rw [show y = z from eq_of_heq hs,show b = d from he]
  have b : Count (fun s : Fork h => x = Branch.next s) 1 := by
    apply Count.unique
    rintro ⟨i,b,y⟩ ⟨j,d,z⟩ hy hz
    have eq := hy.symm.trans hz
    obtain rfl : i = j := Fin.succ_inj.mp (congrArg Sigma.fst eq)
    have hh : Fin.snoc (α:=fun _ => Bool) y b = Fin.snoc (α:=fun _ => Bool) z d :=
      eq_of_heq (Sigma.mk.inj eq).2
    have hb : b = d := by simpa using congrFun hh (Fin.last _)
    have hyz : y = z := funext fun k => by simpa using congrFun hh k.castSucc
    rw [hb,hyz]
  have l := a.map Branch.next (t:=fun y => ∃ s, x = Branch.prev s ∧ y = Branch.next s)
    (by rintro _ ⟨s,h,rfl⟩; exact ⟨s,h,rfl⟩)
  have t := b.map Branch.prev (t:=fun y => ∃ s, y = Branch.prev s ∧ x = Branch.next s)
    (by rintro _ ⟨s,rfl,h⟩; exact ⟨s,h,rfl⟩)
  exact (e.add (l.add t)).sub (by
    rintro _ (h|⟨s,h|h⟩)
    · exact .inl h
    · exact .inr (.inl ⟨s,h⟩)
    exact .inr (.inr ⟨s,h⟩))
end CriticalSets.Rail
