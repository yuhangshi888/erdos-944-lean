import CriticalSets.Cochain

/-! A cochain form of the signed-labelling obstruction in Tucker's lemma. -/
noncomputable section
namespace CriticalSets.Cube
open scoped Classical

variable {B : Type*}
abbrev Sign (B : Type*) := B × Bool
def opp (x : Sign B) : Sign B := (x.1, !x.2)
def Compatible (x y : Sign B) : Prop := x ≠ opp y

@[simp] lemma opp_opp (x : Sign B) : opp (opp x) = x := by simp [opp]

variable [Fintype B]

private def code (l : List (Sign B)) : ℕ :=
  (Fintype.equivFin (Finset (Sign B)) l.toFinset).val

private lemma code_perm {l s : List (Sign B)} (h : l.Perm s) : code l = code s := by
  have he : l.toFinset = s.toFinset := by
    ext x
    simp only [List.mem_toFinset, h.mem_iff]
  unfold code
  rw [he]

private lemma code_diff {l : List (Sign B)} (h : NearList Compatible l) (hne : l ≠ []) :
    code l ≠ code (l.map opp) := by
  intro he
  have he' := (Fintype.equivFin (Finset (Sign B))).injective (Fin.ext he :
    Fintype.equivFin _ l.toFinset = Fintype.equivFin _ (l.map opp).toFinset)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hmem : opp x ∈ l := by
    rw [← List.mem_toFinset, he', List.mem_toFinset]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  exact h _ hmem _ hx rfl

/-- An antipodal choice on every nonempty compatible face splits the
coboundary into two summands. -/
def side : ℕ → Co (Sign B)
  | 0, l => if l = [] then 1 else 0
  | n+1, l => if code l < code (l.map opp) then D (side n) l else 0

lemma side_symm (n : ℕ) : SymmCo (side n : Co (Sign B)) := by
  induction n with
  | zero =>
    intro l s h
    have he : (l = []) ↔ (s = []) := by rw [← List.length_eq_zero_iff, h.length_eq, List.length_eq_zero_iff]
    simp only [side, he]
  | succ n ih =>
    intro l s h
    rw [side, side, code_perm h, code_perm (h.map opp), ih.D h]

lemma side_alt (n : ℕ) : Alternating (side n : Co (Sign B)) := by
  induction n with
  | zero =>
    intro l h
    simp [side, show l ≠ [] by intro h'; subst l; simp at h]
  | succ n ih =>
    intro l h
    simp [side, ih.D (side_symm n) l h]

private lemma split_side (n : ℕ) {l : List (Sign B)} (h : NearList Compatible l)
    (he : D (side n) l = D (side n) (l.map opp)) :
    side (n+1) l + side (n+1) (l.map opp) = D (side n) l := by
  cases l with
  | nil => simp [side, D]
  | cons x l =>
    have hne := code_diff h (List.cons_ne_nil _ _)
    have hh : (opp ∘ opp : Sign B → Sign B) = id := funext opp_opp
    rw [side, side, List.map_map, hh, List.map_id, ← he]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · simp only [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le), zero_add]


lemma side_id (n : ℕ) {l : List (Sign B)} (h : NearList Compatible l) :
    side (n+1) l + side (n+1) (l.map opp) = D (side n) l := by
  apply split_side n h
  induction n generalizing l with
  | zero =>
    rw [← show pull opp (D (side 0)) l = D (side 0) (l.map opp) from rfl, pull_D]
    have he : pull opp (side 0) = (side 0 : Co (Sign B)) := by
      funext s; simp [pull, side]
    rw [he]
  | succ n ih =>
    have ha : D (side (n+1) + pull opp (side (n+1))) l = D (D (side n)) l :=
      D_congr (fun s sub => split_side n (h.sub sub) (ih (h.sub sub)))
    rw [D_add, Pi.add_apply, ← pull_D, D_D, Pi.zero_apply] at ha
    change D (side (n+1)) l + D (side (n+1)) (l.map opp) = 0 at ha
    exact add_right_cancel (ha.trans (dbl _).symm)

lemma side_overflow {l : List (Sign B)} (h : NearList Compatible l)
    (hl : Fintype.card B < l.length) (n : ℕ) : side n l = 0 := by
  apply side_alt
  intro hd
  have he : (l.map Prod.fst).Nodup := hd.map_on (by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy (e : x = y)
    subst y
    have hn := h _ hx _ hy
    cases a <;> cases b <;> first | rfl | exact (hn rfl).elim)
  have ht := he.length_le_card
  rw [List.length_map] at ht
  exact hl.not_ge ht

end CriticalSets.Cube
