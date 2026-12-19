import CriticalSets.PaintPools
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

variable [Fintype G]
def launch (g : G) (y : Room A J h r) :=
  ∃ p, H.emit p = g ∧ M.reach P D p y
def inner (g : G) (y : Room A J h r) :=
  (∃ x, Q.one x = y ∧ H.gs D.toChart g x) ∨
  ∃ k a, Q.many k a = y ∧ H.gg D.toChart g k ∧ Fintype.equivFin G g < Fintype.equivFin G k
def light (g : G) (y : Room A J h r) :=
  launch (M:=M) (H:=H) P D g y ∧ inGrid (loc y).2.2
def full (g : G) (y : Room A J h r) :=
  Q.inner D g y ∨ (launch (M:=M) (H:=H) P D g y ∧ ¬inGrid (loc y).2.2)
def fire (g : G) (a : Fin (2*s)) (y : Room A J h r) :=
  Q.full P D g y ∨ a.val < s ∧ light (M:=M) (H:=H) P D g y

def arrow (x y : Room A J h r) :=
  ∃ t : G × Fin (2*s), Q.many t.1 t.2 = x ∧ Q.fire P D t.1 t.2 y

lemma toGo {x y} (h : Q.arrow P D x y) : Q.Go P D x y := by
  rcases h with ⟨⟨g,a⟩,rfl,((⟨z,rfl,h⟩|⟨k,b,rfl,h,_⟩)|⟨⟨p,rfl,h⟩,ht⟩)|⟨ha,⟨p,rfl,h⟩,_⟩⟩
  · exact .gs _ _ _ h
  · exact .gg _ _ _ _ h
  · exact .out p a y h (fun he => (ht (by rw [h.1]; exact he)).elim)
  exact .out p a y h (fun _ => ha)

lemma ex_go {x y} (h : Q.Go P D x y) : Q.arrow P D x y ∨ Q.arrow P D y x := by
  cases h with
  | gs g a x h => exact Or.inl ⟨(g,a),rfl,.inl (.inl (.inl ⟨x,rfl,h⟩))⟩
  | gg g a k b h =>
    rcases lt_trichotomy (Fintype.equivFin G g) (Fintype.equivFin G k) with e|e|e
    · exact Or.inl ⟨(g,a),rfl,.inl (.inl (.inr ⟨k,b,rfl,h,e⟩))⟩
    · obtain rfl := (Fintype.equivFin G).injective e
      exact ((h.2.2.2.2 (start M (Q.many g a))).1.1 rfl).elim
    exact Or.inr ⟨(k,b),rfl,.inl (.inl (.inr ⟨g,a,rfl,gg_flip D h,e⟩))⟩
  | out p a _ he cut =>
    refine .inl ⟨(H.emit p,a),rfl,?_⟩
    by_cases ht : inGrid (loc y).2.2
    · rw [he.1] at ht
      exact .inr ⟨cut ht,⟨_,rfl,he⟩,by rw [he.1]; exact ht⟩
    exact .inl (.inr ⟨⟨_,rfl,he⟩,ht⟩)

lemma arrow_cases {g a y} (h : Q.arrow P D (Q.many g a) y) :
    Q.inner D g y ∨ launch (M:=M) (H:=H) P D g y := by
  rcases h with ⟨⟨k,b⟩,e,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Q.put.injective e))
  exact h.elim (fun h => h.imp_right And.left) (fun h => .inr h.2.1)

include hH
lemma noInner {g y} (hi : Q.inner D g y) (hl : launch (M:=M) (H:=H) P D g y) : False := by
  obtain ⟨p,rfl,hp⟩ := hl
  have he : (loc y).2.1 = H.gi (H.emit p)+1 := by rw [hp.1,(hH.port p).2.1]; rfl
  apply (by decide : ∀ i : Arm, i ≠ i+1) (H.gi (H.emit p))
  rcases hi with ⟨x,rfl,h⟩|⟨k,a,rfl,h,_⟩
  · rw [Q.loc_s] at he; exact (h.1 p rfl).trans he
  rw [Q.loc_g] at he; exact h.1.trans he

lemma disjoint {g y} (hf : Q.full P D g y) (hl : light (M:=M) (H:=H) P D g y) : False :=
  hf.elim (fun h => Q.noInner P D hH h hl.1) (fun h => h.2 hl.2)

lemma arrow_asymm {x y} (h : Q.arrow P D x y) (e : Q.arrow P D y x) : False := by
  obtain ⟨_,g,a,rfl⟩ := Go.src_core Q P D (Q.toGo P D h)
  obtain ⟨_,k,b,rfl⟩ := Go.src_core Q P D (Q.toGo P D e)
  have aux {g a k b} (he : Q.arrow P D (Q.many g a) (Q.many k b)) :
      (H.gi g = H.gi k ∧ Fintype.equivFin G g < Fintype.equivFin G k) ∨
      H.gi k = H.gi g + 1 := by
    rcases Q.arrow_cases P D he with (⟨x,hx,_⟩|⟨t,u,ht,hg,hl⟩)|⟨p,rfl,hh⟩
    · cases Q.put.injective hx
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Q.put.injective ht))
      exact .inl ⟨hg.1,hl⟩
    · have h := Q.out_loc P D hH a hh
      rw [Q.loc_g,Q.loc_g] at h; exact .inr h
  have hn := (by decide : ∀ i : Arm, i ≠ i+1)
  rcases aux h with ⟨hg,hk⟩|hg <;> rcases aux e with ⟨he,hl⟩|he
  · exact lt_asymm hk hl
  · exact hn _ (hg.symm.trans he)
  · exact hn _ (he.symm.trans hg)
  rw [he] at hg
  exact (by decide : ∀ i : Arm, i ≠ i+1+1) _ hg

end MapTo
end CriticalSets.Rail
