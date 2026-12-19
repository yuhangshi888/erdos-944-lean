import CriticalSets.Recolor
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Orienting the required incidences. Each out-neighbourhood has just
one colour when its source is deleted. An edge between two wide arrays
is either oriented both ways or advances one step around the four arms.
This rules out triangles. -/

noncomputable section
namespace CriticalSets.Placement
open SimpleGraph
open scoped Classical
variable {C B J S G V : Type} {E h m : ℕ}
variable {P : Palette C J} {D : Design C B J E h S G}
variable (R : Placement P D V m) (H : D.Valid P)

def sends (x y : V) : Prop :=
  ¬Name.narrow (R.loc x).2 ∧ R.paint H x y = (R.loc x).2.1.z

def arrow (x y : V) : Prop :=
  R.sends H x y ∧ (Name.narrow (R.loc y).2 ∨ R.sends H y x ∨
    (R.loc y).1 = (R.loc x).1 + 1)

def graph : SimpleGraph V where
  Adj v y := v ≠ y ∧ (R.arrow H v y ∨ R.arrow H y v) ∧
    ∀ x, v ≠ x → y ≠ x → R.paint H x v ≠ R.paint H x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,fun x hy hv => (h.2.2 x hv hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma back {x y z : V} (hxy : (R.graph H).Adj x y) (hyz : (R.graph H).Adj y z)
    (hzx : (R.graph H).Adj z x) (h : R.sends H x y) :
    R.sends H z x ∧ (R.loc x).1 = (R.loc z).1 + 1 := by
  have hn : ¬R.sends H x z := fun a =>
    hyz.2.2 x hxy.ne.symm hzx.ne (h.2.trans a.2.symm)
  rcases hzx.2.1 with a|a
  · exact ⟨a.1, (a.2.resolve_left h.1).resolve_left hn⟩
  exact (hn a.1).elim

private lemma no_cycle {x y z : V} (hxy : (R.graph H).Adj x y) (hyz : (R.graph H).Adj y z)
    (hzx : (R.graph H).Adj z x) (h : R.sends H x y) : False := by
  obtain ⟨hz,ex⟩ := R.back H hxy hyz hzx h
  obtain ⟨hy,ez⟩ := R.back H hzx hxy hyz hz
  obtain ⟨_,ey⟩ := R.back H hyz hzx hxy hy
  rw [ez,ey] at ex
  exact (by decide : ∀ i : Arm, i ≠ i + 1 + 1 + 1) _ ex

theorem triangle_free : (R.graph H).CliqueFree 3 := by
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp ht
  rcases hxy.2.1 with a|a
  · exact R.no_cycle H hxy hyz hxz.symm a.1
  · exact R.no_cycle H hxy.symm hxz hyz.symm a.1

lemma at_group (g : G) (t : Fin m) :
    (R.world H (R.put (.inr (g,t)))).move (D.go g) (D.gt g) := by
  let x := R.put (.inr (g,t))
  have ht := (R.target H x x).mpr rfl
  unfold x at ht
  rw [R.agroup] at ht
  refine ⟨ht,?_⟩
  change Name.grid (D.gt g) = (R.loc (R.put (.inr (g,t)))).2
  rw [R.agroup]

lemma arrowGS (g : G) (t : Fin m) (s : S) (hgs : D.GS g s) :
    R.arrow H (R.put (.inr (g,t))) (R.put (.inl s)) := by
  refine ⟨⟨?_,?_⟩, Or.inl ?_⟩
  · rw [R.agroup]; exact Name.grid_wide _
  · rw [R.paintS,R.agroup]
    exact (hgs _).2 (R.at_group H g t)
  · rw [R.asingle]; exact Name.line_narrow _

lemma sendsGG (g k : G) (s t : Fin m) (hgg : D.GG g k) :
    R.sends H (R.put (.inr (g,s))) (R.put (.inr (k,t))) := by
  let x := R.put (.inr (g,s))
  let w := R.world H x
  have mg : w.move (D.go g) (D.gt g) := R.at_group H g s
  refine ⟨?_,?_⟩
  · rw [R.agroup]; exact Name.grid_wide _
  rw [R.agroup]
  rcases R.paintG H x k t with e | ⟨mk,_⟩
  · exact e.trans ((hgg w).1.2 mg)
  · have heq : D.gt g = D.gt k := congrArg Prod.fst (mg.2.trans mk.2.symm)
    have bad : D.gc w g = D.gc w k := by
      rw [(H.groups w g).1 mg.1,heq,(H.groups w k).1 mk.1]
    exact ((hgg w).1.1 bad).elim

lemma arrowGG (g k : G) (s t : Fin m) (hgg : D.GG g k) :
    R.arrow H (R.put (.inr (g,s))) (R.put (.inr (k,t))) :=
  ⟨R.sendsGG H _ _ _ _ hgg, .inr (.inl (R.sendsGG H _ _ _ _
    (fun w => (hgg w).symm)))⟩

lemma arrowOut (i : Arm) (u : Name C B E) (c : C) (t : Word h) (s : Fin m)
    (y : V) (hy : R.loc y = (i+1,u)) :
    R.arrow H (R.put (.inr (D.emit i u c t,s))) y := by
  let g := D.emit i u c t
  let x := R.put (.inr (g,s))
  let w := R.world H x
  have hs : w.role i = 1 := by
    have hs := (R.at_group H g s).1
    rw [show D.go g = i from H.emitted _ _ _ _] at hs
    exact hs
  have hi : w.role (R.loc y).1 = 2 := by
    rw [hy]; change w.role (i+1) = 2
    rw [w.role_next,hs]; decide
  refine ⟨⟨?_,?_⟩,.inr (.inr ?_)⟩
  · rw [R.agroup]; exact Name.grid_wide _
  · have e : R.paint H x y = R.base w y := by
      rcases (R.paint_spec H x y).1 with e|⟨⟨e,_⟩,_⟩
      · exact e
      have ht : w.role (R.loc y).1 = 1 := (R.target H x y).mpr (congrArg Prod.fst e)
      exact (by decide : (2 : Arm) ≠ 1) (hi.symm.trans ht) |>.elim
    have he := e.trans ((R.follows H w y).2.1 hi)
    rw [hy] at he
    rw [R.agroup]
    exact he.trans (H.buffer i u c t).symm
  · rw [R.agroup,hy]
    exact congrArg (· + 1) (H.emitted i u c t).symm

end CriticalSets.Placement
