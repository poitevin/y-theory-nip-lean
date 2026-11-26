import YTheoryNIP.StepThree
import YTheoryNIP.WeakPairLimit

/-! Compare the weak-pair limit theorem with the manuscript's full coordinate space. -/

namespace YTheoryNIP.WeakPairLimit

open Filter HilbertCoordinates Set
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

variable {I : Type*} [LinearOrder I] [OrderBot I]

private def omitLeastColumn (x : StepThree.FullSpace I) : OmittedColumn.Space I :=
  ((StepThree.fullHilbertIso I).symm x).fst

private theorem omitLeastColumn_row (x : StepThree.FullSpace I) (i : I) :
    (omitLeastColumn x).fst i = x.fst i := by
  conv_rhs => rw [← (StepThree.fullHilbertIso I).apply_symm_apply x]
  rfl

private theorem omitLeastColumn_col (x : StepThree.FullSpace I) (j : OmittedColumn.Columns I) :
    (omitLeastColumn x).snd j = x.snd j.val := by
  conv_rhs => rw [← (StepThree.fullHilbertIso I).apply_symm_apply x]
  exact (StepThree.columnsIso_left I _ j).symm

private theorem omitLeastColumn_add (x y : StepThree.FullSpace I) :
    omitLeastColumn (x + y) = omitLeastColumn x + omitLeastColumn y := by
  simp only [omitLeastColumn, map_add, WithLp.add_fst]

private theorem weaklyNull_omitLeastColumn {z : ℕ → StepThree.FullSpace I} (hz : WeaklyNull z) :
    WeaklyNull (fun n => omitLeastColumn (z n)) := by
  let e := StepThree.fullHilbertIso I
  intro v
  refine (hz (e (WithLp.toLp 2 (v, 0)))).congr fun n => ?_
  rw [← e.symm.inner_map_map, e.symm_apply_apply]
  simp [omitLeastColumn, e]

private theorem omitLeastColumn_q (x : StepThree.FullSpace I) :
    OmittedColumn.q I (omitLeastColumn x) = StepThree.fullQ I x := by
  rw [OmittedColumn.q_apply, StepThree.fullQ, CoordinateSeminorm.seminorm_apply]
  congr 1
  funext p
  change |(omitLeastColumn x).fst p.row + (omitLeastColumn x).snd ⟨p.col, bot_lt_of_lt p.row_lt_col⟩| =
    |x.fst p.row + x.snd p.col|
  rw [omitLeastColumn_row, omitLeastColumn_col]

private theorem omitLeastColumn_rightExtreme (x : StepThree.FullSpace I) (i : I) (sign : Bool) :
    extreme sign (omitLeastColumn x).snd (rightOf i) = extreme sign x.snd (Ioi i) := by
  unfold extreme
  congr 1
  ext t
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.val, hj, congrArg (signed sign) (omitLeastColumn_col x j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    let c : OmittedColumn.Columns I := ⟨j, bot_lt_of_lt hj⟩
    exact ⟨c, hj, congrArg (signed sign) (omitLeastColumn_col x c)⟩

/-- The shared subsequence gives the extrema and the formula for every full-space translate. -/
theorem exists_fullSpace_translated_limits [NoMaxOrder I] [Countable I]
    {z : ℕ → StepThree.FullSpace I}
    (hz : WeaklyNull z) :
    ∃ L : Limits (fun n => omitLeastColumn (z n)),
      Tendsto (fun n => StepThree.fullQ I (z (L.subseq n))) atTop (𝓝 L.κ) ∧
      (∀ i sign, Tendsto (fun n => extreme sign (z (L.subseq n)).snd (Ioi i))
        atTop (𝓝 (L.b i sign))) ∧
      (∀ (j : InfiniteColumns I) sign,
        Tendsto (fun n => extreme sign (z (L.subseq n)).fst (Iio j.val.val))
          atTop (𝓝 (L.a j sign))) ∧
      ∀ s : StepThree.FullSpace I,
        Tendsto (fun n => StepThree.fullQ I (s + z (L.subseq n))) atTop
          (𝓝 (max (max (StepThree.fullQ I s) L.κ)
            (max (⨆ (i : I) (sign : Bool), |s.fst i + signed sign (L.b i sign)|)
              (⨆ (j : InfiniteColumns I) (sign : Bool),
                |s.snd j.val.val + signed sign (L.a j sign)|)))) := by
  obtain ⟨L, hL⟩ := exists_translated_limits (weaklyNull_omitLeastColumn hz)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · simpa only [omitLeastColumn_q] using L.q_tendsto
  · intro i sign
    simpa only [omitLeastColumn_rightExtreme] using L.b_tendsto i sign
  · intro j sign
    have hrow (x : StepThree.FullSpace I) : (omitLeastColumn x).fst = x.fst := by
      apply lp.ext
      funext i
      exact omitLeastColumn_row x i
    simpa only [hrow] using L.a_tendsto j sign
  · intro s
    simpa only [profileQ, omitLeastColumn_q, omitLeastColumn_row, omitLeastColumn_col,
      ← omitLeastColumn_add] using hL (omitLeastColumn s)

#print axioms exists_fullSpace_translated_limits

end
end YTheoryNIP.WeakPairLimit
