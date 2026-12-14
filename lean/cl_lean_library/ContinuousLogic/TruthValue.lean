import ContinuousLogic.UniformContinuity
import Mathlib.Topology.UnitInterval

/-!
# Truth values

Continuous formulas take values in the closed unit interval.  Following BBHU,
zero means true and one means false.
-/

namespace ContinuousLogic

open scoped NNReal

/-- The truth-value interval for bounded continuous logic. -/
abbrev TruthValue := Set.Icc (0 : ℝ) 1

/-- The value of a true condition. -/
def trueValue : TruthValue := ⟨0, by constructor <;> norm_num⟩

/-- The value of a maximally false condition. -/
def falseValue : TruthValue := ⟨1, by constructor <;> norm_num⟩

@[simp]
theorem trueValue_coe : (trueValue : ℝ) = 0 :=
  rfl

@[simp]
theorem falseValue_coe : (falseValue : ℝ) = 1 :=
  rfl

/-- Multiply two truth values, viewed as numbers in the unit interval. -/
def TruthValue.product (first second : TruthValue) : TruthValue :=
  ⟨(first : ℝ) * (second : ℝ), by
    constructor
    · exact mul_nonneg first.2.1 second.2.1
    · exact mul_le_one₀ first.2.2 second.2.1 second.2.2⟩

@[simp]
theorem TruthValue.coe_product (first second : TruthValue) :
    (TruthValue.product first second : ℝ) =
      (first : ℝ) * (second : ℝ) :=
  rfl

/-- Multiplication by a strictly positive truth value preserves its zero
locus. -/
theorem TruthValue.product_eq_trueValue_iff {weight value : TruthValue}
    (hweight : 0 < (weight : ℝ)) :
    TruthValue.product weight value = trueValue ↔ value = trueValue := by
  constructor
  · intro h
    apply Subtype.ext
    have hreal := congrArg ((↑·) : TruthValue → ℝ) h
    simp only [coe_product, trueValue_coe] at hreal ⊢
    exact (mul_eq_zero.mp hreal).resolve_left (ne_of_gt hweight)
  · rintro rfl
    apply Subtype.ext
    simp

/-- The positive part of `left - right`.  Its zero set expresses
`left ≤ right` inside the truth-value interval. -/
def TruthValue.positiveDifference (left right : TruthValue) : TruthValue :=
  ⟨max ((left : ℝ) - (right : ℝ)) 0, by
    constructor
    · exact le_max_right _ _
    · apply max_le
      · linarith [left.2.2, right.2.1]
      · norm_num⟩

@[simp]
theorem TruthValue.positiveDifference_coe (left right : TruthValue) :
    (TruthValue.positiveDifference left right : ℝ) =
      max ((left : ℝ) - (right : ℝ)) 0 :=
  rfl

@[simp]
theorem TruthValue.positiveDifference_eq_trueValue_iff
    (left right : TruthValue) :
    TruthValue.positiveDifference left right = trueValue ↔ left ≤ right := by
  rw [Subtype.ext_iff]
  simp only [TruthValue.positiveDifference_coe, trueValue_coe]
  rw [max_eq_right_iff]
  exact sub_nonpos

/-- The arithmetic mean of two truth values. -/
noncomputable def TruthValue.average (left right : TruthValue) : TruthValue :=
  ⟨((left : ℝ) + (right : ℝ)) / 2, by
    constructor
    · exact div_nonneg (add_nonneg left.2.1 right.2.1) (by norm_num)
    · linarith [left.2.2, right.2.2]⟩

@[simp]
theorem TruthValue.average_coe (left right : TruthValue) :
    (TruthValue.average left right : ℝ) =
      ((left : ℝ) + (right : ℝ)) / 2 :=
  rfl

theorem truthValue_nonempty : Nonempty TruthValue :=
  ⟨trueValue⟩

/-- The truth-value metric has diameter at most one. -/
theorem truthValue_dist_le_one (x y : TruthValue) : dist x y ≤ 1 := by
  change dist (x : ℝ) (y : ℝ) ≤ 1
  rw [Real.dist_eq]
  exact abs_sub_le_iff.2 ⟨by linarith [x.2.2, y.2.1], by linarith [x.2.1, y.2.2]⟩

/-- The truth-value `nndist` has diameter at most one. -/
theorem truthValue_nndist_le_one (x y : TruthValue) : nndist x y ≤ 1 := by
  exact_mod_cast truthValue_dist_le_one x y

/-- The metric distance between two truth values, regarded again as a truth
value. -/
def TruthValue.metricDistance (first second : TruthValue) : TruthValue :=
  ⟨dist first second, dist_nonneg,
    truthValue_dist_le_one first second⟩

@[simp]
theorem TruthValue.metricDistance_coe (first second : TruthValue) :
    (TruthValue.metricDistance first second : ℝ) = dist first second :=
  rfl

@[simp]
theorem TruthValue.metricDistance_eq_trueValue_iff
    (first second : TruthValue) :
    TruthValue.metricDistance first second = trueValue ↔ first = second := by
  rw [Subtype.ext_iff]
  simp [TruthValue.metricDistance_coe]

/-- Coercions of a truth-value family to `ℝ` are uniformly bounded above. -/
theorem bddAbove_truthValueCoeRange {ι : Type*} (values : ι → TruthValue) :
    BddAbove (Set.range fun i ↦ (values i : ℝ)) := by
  rw [bddAbove_def]
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (values i).2.2

/-- Coercions of a truth-value family to `ℝ` are uniformly bounded below. -/
theorem bddBelow_truthValueCoeRange {ι : Type*} (values : ι → TruthValue) :
    BddBelow (Set.range fun i ↦ (values i : ℝ)) := by
  rw [bddBelow_def]
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (values i).2.1

/-- Every nonempty truth-value family has an element within every positive
real error above its infimum. -/
theorem exists_lt_iInf_add {ι : Type*} [Nonempty ι]
    (values : ι → TruthValue) (ε : ℝ) (hε : 0 < ε) :
    ∃ i, (values i : ℝ) < (↑(⨅ j, values j) : ℝ) + ε := by
  have hlt : (⨅ i, (values i : ℝ)) < (⨅ i, (values i : ℝ)) + ε := by
    linarith
  obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨i, by simpa only [Set.Icc.coe_iInf zero_le_one] using hi⟩

/-- Every nonempty truth-value family has an element within every positive
real error below its supremum. -/
theorem exists_iSup_lt_add {ι : Type*} [Nonempty ι]
    (values : ι → TruthValue) (ε : ℝ) (hε : 0 < ε) :
    ∃ i, (↑(⨆ j, values j) : ℝ) < (values i : ℝ) + ε := by
  have hlt : (⨆ i, (values i : ℝ)) - ε < ⨆ i, (values i : ℝ) := by
    linarith
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hlt
  refine ⟨i, ?_⟩
  simp only [Set.Icc.coe_iSup zero_le_one]
  linarith

/-- Supremum over a nonempty family does not enlarge a uniform real error. -/
theorem abs_coe_iSup_sub_coe_iSup_le {ι : Type*} [Nonempty ι]
    (first second : ι → TruthValue) {ε : ℝ}
    (h : ∀ i, |(first i : ℝ) - (second i : ℝ)| ≤ ε) :
    |(↑(⨆ i, first i) : ℝ) - (↑(⨆ i, second i) : ℝ)| ≤ ε := by
  rw [Set.Icc.coe_iSup zero_le_one, Set.Icc.coe_iSup zero_le_one,
    abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro i
    exact ((sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h i)).1).trans
      (add_le_add_right
        (le_ciSup (bddAbove_truthValueCoeRange second) i) ε))
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro i
    exact ((sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h i)).2).trans
      (add_le_add_right
        (le_ciSup (bddAbove_truthValueCoeRange first) i) ε))

/-- Infimum over a nonempty family does not enlarge a uniform real error. -/
theorem abs_coe_iInf_sub_coe_iInf_le {ι : Type*} [Nonempty ι]
    (first second : ι → TruthValue) {ε : ℝ}
    (h : ∀ i, |(first i : ℝ) - (second i : ℝ)| ≤ ε) :
    |(↑(⨅ i, first i) : ℝ) - (↑(⨅ i, second i) : ℝ)| ≤ ε := by
  rw [Set.Icc.coe_iInf zero_le_one, Set.Icc.coe_iInf zero_le_one,
    abs_sub_le_iff]
  constructor
  · have hlower : (⨅ i, (first i : ℝ)) - ε ≤ ⨅ i, (second i : ℝ) := by
      apply le_ciInf
      intro i
      have hle : (first i : ℝ) - ε ≤ (second i : ℝ) := by
        linarith [(abs_sub_le_iff.mp (h i)).1]
      exact (sub_le_sub_right
        (ciInf_le (bddBelow_truthValueCoeRange first) i) ε).trans hle
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp hlower)
  · have hlower : (⨅ i, (second i : ℝ)) - ε ≤ ⨅ i, (first i : ℝ) := by
      apply le_ciInf
      intro i
      have hle : (second i : ℝ) - ε ≤ (first i : ℝ) := by
        linarith [(abs_sub_le_iff.mp (h i)).2]
      exact (sub_le_sub_right
        (ciInf_le (bddBelow_truthValueCoeRange second) i) ε).trans hle
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp hlower)

/-- Supremum over a nonempty family is nonexpansive for uniform `nndist`
bounds. -/
theorem nndist_iSup_le {ι : Type*} [Nonempty ι]
    (first second : ι → TruthValue) {ε : ℝ≥0}
    (h : ∀ i, nndist (first i) (second i) ≤ ε) :
    nndist (⨆ i, first i) (⨆ i, second i) ≤ ε := by
  rw [← NNReal.coe_le_coe]
  change |(↑(⨆ i, first i) : ℝ) - (↑(⨆ i, second i) : ℝ)| ≤ (ε : ℝ)
  apply abs_coe_iSup_sub_coe_iSup_le
  intro i
  rw [← Real.dist_eq]
  exact_mod_cast h i

/-- Infimum over a nonempty family is nonexpansive for uniform `nndist`
bounds. -/
theorem nndist_iInf_le {ι : Type*} [Nonempty ι]
    (first second : ι → TruthValue) {ε : ℝ≥0}
    (h : ∀ i, nndist (first i) (second i) ≤ ε) :
    nndist (⨅ i, first i) (⨅ i, second i) ≤ ε := by
  rw [← NNReal.coe_le_coe]
  change |(↑(⨅ i, first i) : ℝ) - (↑(⨅ i, second i) : ℝ)| ≤ (ε : ℝ)
  apply abs_coe_iInf_sub_coe_iInf_le
  intro i
  rw [← Real.dist_eq]
  exact_mod_cast h i

end ContinuousLogic
