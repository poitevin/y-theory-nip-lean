import Mathlib.Order.SuccPred.Basic
import YTheoryNIP.GraphLanguage

/-! First-row order and recovery of the two indices (Lemma 3.3). -/

namespace YTheoryNIP
namespace CellGraph

variable {I : Type*} [LinearOrder I] [OrderBot I] [SuccOrder I] [NoMaxOrder I]

/-- The cell `p_j = (c,j)`, where `c` is the least index. -/
def firstRowCell {j : I} (hj : ⊥ < j) : Cell I :=
  ⟨⊥, j, hj⟩

/-- The cell `(c,s(c))`. -/
def corner : Cell I :=
  firstRowCell (Order.lt_succ ⊥)

theorem realize_thetaCorner (o : Cell I) :
    thetaCorner.Realize ![o] ↔ o = corner := by
  rw [realize_thetaCorner_iff_neighborhood]
  constructor
  · intro h
    have hle : Order.succ (⊥ : I) ≤ o.col :=
      Order.succ_le_of_lt (bot_lt_of_lt o.row_lt_col)
    rcases hle.eq_or_lt with hcol | hcol
    · have hrow : o.row = ⊥ :=
        Order.lt_succ_bot_iff.mp (hcol ▸ o.row_lt_col)
      exact Cell.ext hrow hcol.symm
    · -- The two neighbors are (i,s(j)) and (k,j), with k chosen in a different row.
      let u : Cell I := ⟨o.row, Order.succ o.col, o.row_lt_col.trans (Order.lt_succ _)⟩
      have refute (k : I) (hk : k < o.col) (hne : k ≠ o.row) : False := by
        let w : Cell I := ⟨k, o.col, hk⟩
        rcases h u w ⟨Or.inl rfl, Or.inr rfl⟩ with hrow | hcol'
        · exact hne hrow.symm
        · exact (Order.lt_succ o.col).ne hcol'.symm
      by_cases hc : o.row = ⊥
      · exact (refute (Order.succ ⊥) hcol (hc ▸ (Order.lt_succ (⊥ : I)).ne')).elim
      · exact (refute ⊥ (bot_lt_of_lt o.row_lt_col) (Ne.symm hc)).elim
  · rintro rfl u w ⟨hu, hw⟩
    have row_eq (g : Cell I) (hg : Parallel g corner) : g.row = ⊥ := by
      rcases hg with hrow | hcol
      · exact hrow
      · apply Order.lt_succ_bot_iff.mp
        change g.row < corner.col
        rw [← hcol]
        exact g.row_lt_col
    exact Or.inl ((row_eq u hu).trans (row_eq w hw).symm)

theorem realize_thetaFirstRow (p : Cell I) :
    thetaFirstRow.Realize ![p] ↔ p.row = ⊥ := by
  rw [realize_thetaFirstRow_iff_exists_corner]
  simp only [realize_thetaCorner, exists_eq_left]
  constructor
  · rintro (hrow | hcol)
    · exact hrow
    · apply Order.lt_succ_bot_iff.mp
      change p.row < corner.col
      rw [← hcol]
      exact p.row_lt_col
  · exact Or.inl

theorem realize_columnBelow_of_firstRow (p g : Cell I) (hp : p.row = ⊥) :
    columnBelow.Realize ![p, g] ↔ ⊥ < g.row ∧ g.col = p.col := by
  rw [realize_columnBelow_iff_incidence, realize_thetaFirstRow]
  constructor
  · rintro ⟨hg, hrow | hcol⟩
    · exact (hg (hrow.trans hp)).elim
    · exact ⟨bot_lt_iff_ne_bot.mpr hg, hcol⟩
  · rintro ⟨hg, hcol⟩
    exact ⟨hg.ne', Or.inr hcol⟩

theorem realize_thetaEarlier (p q : Cell I) :
    thetaEarlier.Realize ![p, q] ↔ p.row = ⊥ ∧ q.row = ⊥ ∧ p.col < q.col := by
  rw [realize_thetaEarlier_iff_columns, realize_thetaFirstRow, realize_thetaFirstRow]
  constructor
  · rintro ⟨hp, hq, hne, h⟩
    have hcols : p.col ≠ q.col := fun heq => hne (Cell.ext (hp.trans hq.symm) heq)
    refine ⟨hp, hq, lt_of_not_ge ?_⟩
    intro hle
    have hlt : q.col < p.col := hle.lt_of_ne hcols.symm
    let g : Cell I := ⟨q.col, p.col, hlt⟩
    have hg : columnBelow.Realize ![p, g] :=
      (realize_columnBelow_of_firstRow p g hp).mpr ⟨bot_lt_of_lt q.row_lt_col, rfl⟩
    obtain ⟨g', hg', hpar⟩ := h g hg
    obtain ⟨_, hg'col⟩ := (realize_columnBelow_of_firstRow q g' hq).mp hg'
    rcases hpar with hr | hc
    · have hlt' := g'.row_lt_col
      rw [← hr, hg'col] at hlt'
      exact (lt_irrefl q.col) hlt'
    · exact hcols (hc.trans hg'col)
  · rintro ⟨hp, hq, hpq⟩
    refine ⟨hp, hq, (fun heq => hpq.ne (congrArg Cell.col heq)), ?_⟩
    intro g hg
    obtain ⟨hrow, hcol⟩ := (realize_columnBelow_of_firstRow p g hp).mp hg
    let g' : Cell I := ⟨g.row, q.col, g.row_lt_col.trans (hcol.symm ▸ hpq)⟩
    exact ⟨g', (realize_columnBelow_of_firstRow q g' hq).mpr ⟨hrow, rfl⟩, Or.inl rfl⟩

/-- Off the first row, `p_j` is the unique first-row neighbor. -/
theorem realize_columnParameter_of_offFirstRow (e p : Cell I) (he : e.row ≠ ⊥) :
    columnParameter.Realize ![e, p] ↔ p = firstRowCell (bot_lt_of_lt e.row_lt_col) := by
  rw [realize_columnParameter_iff_incidence, realize_thetaFirstRow]
  constructor
  · rintro ⟨hp, hrow | hcol⟩
    · exact (he (hrow.trans hp)).elim
    · exact Cell.ext hp hcol.symm
  · rintro rfl
    exact ⟨rfl, Or.inr rfl⟩

/-- In its own column an off-row cell is the witness for accessibility. -/
theorem accessible_self_witness (e : Cell I) (he : e.row ≠ ⊥) :
    ¬ thetaFirstRow.Realize ![e] ∧ Parallel e e ∧
      Parallel e (firstRowCell (bot_lt_of_lt e.row_lt_col)) :=
  ⟨fun h => he ((realize_thetaFirstRow e).mp h), parallel_refl e, Or.inr rfl⟩

theorem realize_accessible_of_offFirstRow (e p : Cell I) (he : e.row ≠ ⊥) :
    accessible.Realize ![e, p] ↔ p.row = ⊥ ∧ e.row < p.col := by
  rw [realize_accessible_iff_exists, realize_thetaFirstRow]
  constructor
  · rintro ⟨hp, g, hg, hge, hgp⟩
    have hC : columnBelow.Realize ![p, g] :=
      (realize_columnBelow_iff_incidence p g).mpr ⟨hg, hgp⟩
    have hcol := ((realize_columnBelow_of_firstRow p g hp).mp hC).2
    refine ⟨hp, ?_⟩
    rcases hge with hr | hc
    · exact hr ▸ hcol ▸ g.row_lt_col
    · exact (hc.symm.trans hcol) ▸ e.row_lt_col
  · rintro ⟨hp, hlt⟩
    refine ⟨hp, ?_⟩
    by_cases hcol : p.col = e.col
    · have hpj : p = firstRowCell (bot_lt_of_lt e.row_lt_col) := Cell.ext hp hcol
      exact ⟨e, hpj.symm ▸ accessible_self_witness e he⟩
    · let g : Cell I := ⟨e.row, p.col, hlt⟩
      exact ⟨g, fun hg => he ((realize_thetaFirstRow g).mp hg), Or.inl rfl, Or.inr rfl⟩

theorem realize_leastAccessible_of_offFirstRow (e p : Cell I) (he : e.row ≠ ⊥) :
    leastAccessible.Realize ![e, p] ↔
      p = firstRowCell (bot_lt_of_lt (Order.lt_succ e.row)) := by
  rw [realize_leastAccessible_iff_minimal, realize_accessible_of_offFirstRow e p he]
  let s : Cell I := firstRowCell (bot_lt_of_lt (Order.lt_succ e.row))
  change _ ↔ p = s
  constructor
  · rintro ⟨⟨hp, hlt⟩, hmin⟩
    have hle : s.col ≤ p.col := Order.succ_le_of_lt hlt
    have hs : accessible.Realize ![e, s] :=
      (realize_accessible_of_offFirstRow e s he).mpr ⟨rfl, Order.lt_succ e.row⟩
    rcases hle.eq_or_lt with hcol | hcol
    · exact Cell.ext hp hcol.symm
    · exact (hmin s hs ((realize_thetaEarlier s p).mpr ⟨rfl, hp, hcol⟩)).elim
  · rintro rfl
    refine ⟨⟨rfl, Order.lt_succ e.row⟩, ?_⟩
    intro q hq hqs
    exact (not_lt_of_ge (Order.succ_le_of_lt
      ((realize_accessible_of_offFirstRow e q he).mp hq).2))
      ((realize_thetaEarlier q s).mp hqs).2.2

theorem realize_recovers_of_offFirstRow (e p q : Cell I) (he : e.row ≠ ⊥) :
    recovers.Realize ![e, p, q] ↔ p = firstRowCell (bot_lt_of_lt e.row_lt_col) ∧
      q = firstRowCell (bot_lt_of_lt (Order.lt_succ e.row)) := by
  simp only [realize_recovers_iff_conditions, realize_thetaFirstRow, he, not_false_eq_true, true_and,
    realize_columnParameter_of_offFirstRow e p he, realize_leastAccessible_of_offFirstRow e q he]

/-- Any witness to the recovery formula is uniquely determined by its two parameters. -/
theorem existsUnique_cell_of_recovers {e p q : Cell I} (h : recovers.Realize ![e, p, q]) :
    ∃! f : Cell I, recovers.Realize ![f, p, q] := by
  refine ⟨e, h, ?_⟩
  intro f hf
  have heRow : e.row ≠ ⊥ := fun he =>
    ((realize_recovers_iff_conditions e p q).mp h).1 ((realize_thetaFirstRow e).mpr he)
  have hfRow : f.row ≠ ⊥ := fun hf' =>
    ((realize_recovers_iff_conditions f p q).mp hf).1 ((realize_thetaFirstRow f).mpr hf')
  obtain ⟨heCol, heSucc⟩ := (realize_recovers_of_offFirstRow e p q heRow).mp h
  obtain ⟨hfCol, hfSucc⟩ := (realize_recovers_of_offFirstRow f p q hfRow).mp hf
  have hsucc := congrArg Cell.col (hfSucc.symm.trans heSucc)
  have hcol := congrArg Cell.col (hfCol.symm.trans heCol)
  exact Cell.ext (Order.succ_strictMono.injective hsucc) hcol

/-- The same first-row cell can fill both parameter slots exactly at a successor column. -/
theorem realize_recovers_same_parameter (e p : Cell I) (he : e.row ≠ ⊥) :
    recovers.Realize ![e, p, p] ↔
      e.col = Order.succ e.row ∧ p = firstRowCell (bot_lt_of_lt e.row_lt_col) := by
  rw [realize_recovers_of_offFirstRow e p p he]
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨congrArg Cell.col (hp.symm.trans hq), hp⟩
  · rintro ⟨hcol, hp⟩
    exact ⟨hp, hp.trans (Cell.ext rfl hcol)⟩

end CellGraph
end YTheoryNIP
