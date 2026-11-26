import ContinuousLogic.Syntax.Formula

/-!
# Closed conditions

Closed conditions compare the value of a sentence with a rational threshold
in the truth-value interval.  Both orientations are included: they are the
closed basic conditions used in compactness and type-space arguments.  Exact
truth is the special upper condition with threshold zero.
-/

namespace ContinuousLogic

universe u v w x

/-- Rational thresholds in the truth-value interval. -/
abbrev RationalTruthValue := Set.Icc (0 : ℚ) 1

/-- The rational threshold zero. -/
def rationalTrueValue : RationalTruthValue :=
  ⟨0, by constructor <;> norm_num⟩

/-- The rational threshold one. -/
def rationalFalseValue : RationalTruthValue :=
  ⟨1, by constructor <;> norm_num⟩

@[simp]
theorem rationalTrueValue_coe : (rationalTrueValue : ℚ) = 0 :=
  rfl

@[simp]
theorem rationalFalseValue_coe : (rationalFalseValue : ℚ) = 1 :=
  rfl

/-- A closed rational condition on a sentence.  `upper φ r` means
`φ ≤ r`, while `lower φ r` means `r ≤ φ`. -/
inductive ClosedCondition (L : Signature.{u, v, w}) : Type (max u v w)
  | upper (sentence : Formula.Sentence L) (threshold : RationalTruthValue)
  | lower (sentence : Formula.Sentence L) (threshold : RationalTruthValue)

namespace ClosedCondition

/-- Satisfaction of a closed condition by a prestructure. -/
noncomputable def SatisfiedBy {L : Signature.{u, v, w}}
    (condition : ClosedCondition L) (M : Prestructure.{u, v, w, x} L) : Prop :=
  match condition with
  | .upper sentence threshold =>
      (Formula.sentenceValue sentence M : ℝ) ≤ ((threshold : ℚ) : ℝ)
  | .lower sentence threshold =>
      ((threshold : ℚ) : ℝ) ≤ (Formula.sentenceValue sentence M : ℝ)

/-- Satisfaction up to an additive real error.  In the lower case the error
is placed on the formula-value side, so both orientations are closed under a
vanishing-error limit. -/
noncomputable def ApproximatelySatisfiedBy {L : Signature.{u, v, w}}
    (condition : ClosedCondition L) (M : Prestructure.{u, v, w, x} L)
    (error : ℝ) : Prop :=
  match condition with
  | .upper sentence threshold =>
      (Formula.sentenceValue sentence M : ℝ) ≤
        ((threshold : ℚ) : ℝ) + error
  | .lower sentence threshold =>
      ((threshold : ℚ) : ℝ) ≤
        (Formula.sentenceValue sentence M : ℝ) + error

/-- Exact satisfaction implies approximate satisfaction at every
nonnegative error. -/
theorem approximatelySatisfiedBy_of_satisfiedBy {L : Signature.{u, v, w}}
    (condition : ClosedCondition L) (M : Prestructure.{u, v, w, x} L)
    {error : ℝ} (hsatisfied : condition.SatisfiedBy M)
    (herror : 0 ≤ error) : condition.ApproximatelySatisfiedBy M error := by
  cases condition with
  | upper sentence threshold =>
      exact hsatisfied.trans (le_add_of_nonneg_right herror)
  | lower sentence threshold =>
      exact hsatisfied.trans (le_add_of_nonneg_right herror)

/-- Exact truth, expressed as the closed condition `φ ≤ 0`. -/
def exact {L : Signature.{u, v, w}} (sentence : Formula.Sentence L) :
    ClosedCondition L :=
  .upper sentence rationalTrueValue

/-- A sentence is exactly true precisely when its exact closed condition is
satisfied. -/
theorem exact_satisfiedBy_iff {L : Signature.{u, v, w}}
    (sentence : Formula.Sentence L) (M : Prestructure.{u, v, w, x} L) :
    (exact sentence).SatisfiedBy M ↔
      Formula.sentenceValue sentence M = trueValue := by
  simp only [exact, SatisfiedBy, rationalTrueValue_coe, Rat.cast_zero]
  change (Formula.sentenceValue sentence M : ℝ) ≤ 0 ↔ _
  constructor
  · intro h
    apply Subtype.ext
    simp only [trueValue_coe]
    exact le_antisymm h (Formula.sentenceValue sentence M).2.1
  · intro h
    rw [h]
    exact le_rfl

/-- The upper condition with threshold one is always satisfied. -/
theorem upper_one_satisfiedBy {L : Signature.{u, v, w}}
    (sentence : Formula.Sentence L) (M : Prestructure.{u, v, w, x} L) :
    (ClosedCondition.upper sentence rationalFalseValue).SatisfiedBy M := by
  simp only [SatisfiedBy, rationalFalseValue_coe, Rat.cast_one]
  change (Formula.sentenceValue sentence M : ℝ) ≤ 1
  exact (Formula.sentenceValue sentence M).2.2

/-- The lower condition with threshold zero is always satisfied. -/
theorem lower_zero_satisfiedBy {L : Signature.{u, v, w}}
    (sentence : Formula.Sentence L) (M : Prestructure.{u, v, w, x} L) :
    (ClosedCondition.lower sentence rationalTrueValue).SatisfiedBy M := by
  simp only [SatisfiedBy, rationalTrueValue_coe, Rat.cast_zero]
  change 0 ≤ (Formula.sentenceValue sentence M : ℝ)
  exact (Formula.sentenceValue sentence M).2.1

end ClosedCondition

end ContinuousLogic
