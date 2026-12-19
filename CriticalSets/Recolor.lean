import CriticalSets.Placement

/-! Puncturing an arbitrary physical vertex. Only members of a single
wide array ever need to change colour. -/

noncomputable section
namespace CriticalSets.Placement
open scoped Classical
variable {C B J S G V : Type} {E h m : ℕ}
variable {P : Palette C J} {D : Design C B J E h S G}
variable (R : Placement P D V m) (H : D.Valid P)

def start (x : V) : Setting C B J E h :=
  ⟨(R.loc x).1 - 1,(R.loc x).2,R.home x,fun _ _ _ => false⟩

def world (x : V) := R.fitted H (R.start x)

def chosen (x y : V) := R.loc x = R.loc y ∧ ¬Name.narrow (R.loc x).2

def rules (x y : V) (c : C) : Prop :=
  let w := R.world H x
  (c = R.base w y ∨ (R.chosen x y ∧ c ≠ w.u.1.z)) ∧
  (y ≠ x → w.role (R.loc y).1 = 1 → ∀ a t, R.hit y (Name.axis P (R.loc y).2 a) t →
    c ≠ Name.out P (R.loc y).2 a w.u w.l t)

lemma target (x y : V) :
    (R.world H x).role (R.loc y).1 = 1 ↔ (R.loc x).1 = (R.loc y).1 := by
  change (R.loc y).1 - ((R.loc x).1 - 1) = 1 ↔ _
  rw [sub_eq_iff_eq_add,add_sub_cancel]
  exact eq_comm

lemma can_paint (x y : V) : ∃ c, R.rules H x y c := by
  let w := R.world H x
  by_cases h : x ≠ y ∧ R.loc x = R.loc y
  · obtain ⟨hne,he⟩ := h
    by_cases hw : Name.narrow (R.loc x).2
    · refine ⟨R.base w y,.inl rfl,?_⟩
      intro _ ht a t hh
      rw [(R.follows H w y).1 ht,← he]
      rw [← he,Name.axis,ite_eq_left hw] at hh
      have hmiss : t ≠ R.home x (Name.axis P (R.loc x).2 a) := by
        rw [Name.axis,ite_eq_left hw]
        intro eq
        apply hne
        exact R.line he hw _ (R.inside x _) (eq ▸ hh)
      change (R.loc x).2.1.t (R.loc x).2.1.plan ≠
        Name.out P (R.loc x).2 a (R.loc x).2 (R.home x) t
      rw [Name.out_zero _ _ _ _ _ hmiss]
      exact (R.loc x).2.1.good
    obtain ⟨j,hj⟩ := R.apart he hw hne
    obtain ⟨c,hc,ha⟩ := Name.covers P (R.loc x).2 hw j
    refine ⟨c,.inr ⟨⟨he,hw⟩,hc⟩,?_⟩
    intro _ _ a t ht
    rw [← he] at ht ⊢
    by_cases heq : a = c
    · subst a
      have hmiss : t ≠ R.home x (Name.axis P (R.loc x).2 c) := by
        rw [ha] at ht ⊢
        exact fun he => hj (he ▸ ht)
      rw [show (R.world H x).u = (R.loc x).2 from rfl,
          show (R.world H x).l = R.home x from rfl,Name.out_zero _ _ _ _ _ hmiss]
      exact hc
    · change c ≠ Name.out P (R.loc x).2 a (R.loc x).2 (R.home x) t
      simp only [Name.out, Name.idle, true_and, ite_true]
      split
      · exact Ne.symm heq
      · exact hc
  refine ⟨R.base w y,.inl rfl,?_⟩
  intro hne ht a t _
  have hdiff : (R.loc y).2 ≠ w.u := by
    intro heq
    exact h ⟨hne.symm,Prod.ext ((R.target H x y).mp ht) heq.symm⟩
  rw [(R.follows H w y).1 ht]
  exact (Name.out_miss P _ _ hdiff a _ t).symm


def paint (x y : V) := (R.can_paint H x y).choose

lemma paint_spec (x y : V) : R.rules H x y (R.paint H x y) :=
  (R.can_paint H x y).choose_spec

lemma paintS (x : V) (s : S) : R.paint H x (R.put (.inl s)) = D.sc (R.world H x) s := by
  rcases (R.paint_spec H x (R.put (.inl s))).1 with he|⟨⟨hl,hn⟩,_⟩
  · exact he.trans (R.baseS _ _)
  · rw [hl,R.asingle] at hn
    exact (hn (Name.line_narrow _)).elim

lemma paintG (x : V) (g : G) (t : Fin m) :
    R.paint H x (R.put (.inr (g,t))) = D.gc (R.world H x) g ∨
    ((R.world H x).move (D.go g) (D.gt g) ∧
      R.paint H x (R.put (.inr (g,t))) ≠ (D.gt g).z) := by
  rcases (R.paint_spec H x (R.put (.inr (g,t)))).1 with he|⟨⟨hl,_⟩,hn⟩
  · exact .inl (he.trans (R.baseG _ _ _))
  · have ha := (R.target H _ _).mpr (congrArg Prod.fst hl)
    rw [R.agroup] at ha hl
    apply Or.inr
    change R.paint H x (R.put (.inr (g,t))) ≠ (R.loc x).2.1.z at hn
    rw [hl] at hn
    exact ⟨⟨ha,congrArg Prod.snd hl.symm⟩,hn⟩

lemma honorGS (x : V) (g : G) (t : Fin m) (s : S) (hgs : D.GS g s) :
    R.paint H x (R.put (.inr (g,t))) ≠ R.paint H x (R.put (.inl s)) := by
  rw [R.paintS]
  rcases R.paintG H x g t with he | ⟨hm,hn⟩
  · rw [he]; exact (hgs _).1
  rw [(hgs _).2 hm]
  exact hn

lemma honorGG (x : V) (g k : G) (s t : Fin m) (hgg : D.GG g k) :
    R.paint H x (R.put (.inr (g,s))) ≠ R.paint H x (R.put (.inr (k,t))) := by
  let w := R.world H x
  obtain ⟨⟨hne,hg⟩,_,hk⟩ := hgg w
  rcases R.paintG H x g s with eg|⟨mg,ng⟩ <;>
    rcases R.paintG H x k t with ek|⟨mk,nk⟩
  · rw [eg,ek]; exact hne
  · rw [eg,hk mk]; exact nk.symm
  · rw [ek,hg mg]; exact ng
  · have heq : D.gt g = D.gt k := congrArg Prod.fst (mg.2.trans mk.2.symm)
    exact (hne (((H.groups w g).1 mg.1).trans
      (by rw [heq,(H.groups w k).1 mk.1]))).elim

/-- The only inter-array edges go from emitted leaves to vertices
in the corresponding slice in the next arm. -/
lemma output (x : V) (i : Arm) (u : Name C B E) (c : C) (t : Word h)
    (s : Fin m) (y : V) (hy : y ≠ x) (hl : R.loc y = (i+1,u))
    (hh : R.hit y (Name.axis P u c) t) :
    R.paint H x (R.put (.inr (D.emit i u c t,s))) ≠ R.paint H x y := by
  let w := R.world H x
  have hs : w.role (R.loc y).1 = w.role i + 1 := by rw [hl]; exact w.role_next i
  have hbase : w.role i ≠ 0 → R.paint H x y = R.base w y := by
    intro hne
    rcases (R.paint_spec H x y).1 with e|⟨⟨e,_⟩,_⟩
    · exact e
    · have ht : w.role (R.loc y).1 = 1 := (R.target H _ _).mpr (congrArg Prod.fst e)
      rw [hs,add_eq_right] at ht
      contradiction
  have hems : w.role i ≠ 1 →
      R.paint H x (R.put (.inr (D.emit i u c t,s))) = D.gc w (D.emit i u c t) := by
    intro hne
    rcases R.paintG H x (D.emit i u c t) s with e|⟨⟨e,_⟩,_⟩
    · exact e
    · rw [H.emitted] at e; contradiction
  rcases arms (w.role i) with he|he|he|he
  · have ht : w.role (R.loc y).1 = 1 := by rw [hs,he,zero_add]
    have ho := (R.paint_spec H x y).2 hy ht c t
    rw [hl] at ho
    rw [hems (he ▸ (by decide : (0 : Arm) ≠ 1)),H.sendA _ _ _ _ _ he]
    exact (ho hh).symm
  · have hi : w.role (R.loc y).1 = 2 := by rw [hs,he]; decide
    have hyi := (R.follows H w y).2.1 hi
    rw [hl] at hyi
    rw [hbase (he ▸ (by decide : (1 : Arm) ≠ 0)),hyi]
    let g := D.emit i u c t
    change R.paint H x (R.put (.inr (g,s))) ≠ u.1.i
    rcases R.paintG H x g s with e|⟨_,hn⟩
    · rw [e,(H.groups w g).1 (by rw [show D.go g = i from H.emitted _ _ _ _]; exact he)]
      exact H.bufferSafe _ _ _ _ _
    rw [← H.buffer i u c t]
    exact hn
  · have hp : w.role (R.loc y).1 = 3 := by rw [hs,he]; decide
    have hyp := (R.follows H w y).2.2 hp
    rw [hl] at hyp
    rw [hbase (he ▸ (by decide : (2 : Arm) ≠ 0)),
      hems (he ▸ (by decide : (2 : Arm) ≠ 1)),H.sendI _ _ _ _ _ he]
    exact hyp.symm
  · have ha : w.role (R.loc y).1 = 0 := by rw [hs,he]; decide
    have hy' : R.loc y = (w.a,u) := Prod.ext (w.role_zero.mp ha) (by rw [hl])
    rw [hbase (he ▸ (by decide : (3 : Arm) ≠ 0)),
      hems (he ▸ (by decide : (3 : Arm) ≠ 1)),H.sendP _ _ _ _ _ he]
    exact (R.suitable H (R.start x) u c t y hy' hh).symm

end CriticalSets.Placement
