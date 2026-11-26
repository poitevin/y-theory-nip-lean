import ContinuousLogic.Elementary.Saturation

/-!
# Violation formulas for rational conditions

This file supplies the analytic normalization needed in the BBHU Proposition
7.10 chain argument.  A rational upper or lower formula condition is converted
to a nonnegative formula whose zero set is exactly the condition.  Reciprocal
upper approximations to that violation formula then recover the original
condition without any special endpoint hypothesis.
-/

namespace ContinuousLogic

noncomputable section

namespace TruthValue

/-- The amount by which `value` exceeds a rational upper threshold. -/
def upperViolation (threshold : RationalTruthValue) (value : TruthValue) :
    TruthValue :=
  ⟨max ((value : ℝ) - ((threshold : ℚ) : ℝ)) 0, by
    constructor
    · exact le_max_right _ _
    · apply max_le
      · have hthreshold : 0 ≤ ((threshold : ℚ) : ℝ) := by
          exact_mod_cast threshold.2.1
        linarith [value.2.2]
      · norm_num⟩

/-- The amount by which `value` falls below a rational lower threshold. -/
def lowerViolation (threshold : RationalTruthValue) (value : TruthValue) :
    TruthValue :=
  ⟨max (((threshold : ℚ) : ℝ) - (value : ℝ)) 0, by
    constructor
    · exact le_max_right _ _
    · apply max_le
      · have hthreshold : ((threshold : ℚ) : ℝ) ≤ 1 := by
          exact_mod_cast threshold.2.2
        linarith [value.2.1]
      · norm_num⟩

theorem continuous_upperViolation (threshold : RationalTruthValue) :
    Continuous (upperViolation threshold) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.sub continuous_const).max continuous_const

theorem continuous_lowerViolation (threshold : RationalTruthValue) :
    Continuous (lowerViolation threshold) := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub continuous_subtype_val).max continuous_const

@[simp]
theorem upperViolation_eq_trueValue_iff (threshold : RationalTruthValue)
    (value : TruthValue) :
    upperViolation threshold value = trueValue ↔
      (value : ℝ) ≤ ((threshold : ℚ) : ℝ) := by
  rw [Subtype.ext_iff]
  simp only [upperViolation, trueValue_coe]
  rw [max_eq_right_iff]
  exact sub_nonpos

@[simp]
theorem lowerViolation_eq_trueValue_iff (threshold : RationalTruthValue)
    (value : TruthValue) :
    lowerViolation threshold value = trueValue ↔
      ((threshold : ℚ) : ℝ) ≤ (value : ℝ) := by
  rw [Subtype.ext_iff]
  simp only [lowerViolation, trueValue_coe]
  rw [max_eq_right_iff]
  exact sub_nonpos

end TruthValue

namespace Connective

/-- Unary connective measuring violation of an upper threshold. -/
def upperViolation (threshold : RationalTruthValue) : Connective 1 :=
  ofContinuous (fun values ↦ TruthValue.upperViolation threshold (values 0))
    ((TruthValue.continuous_upperViolation threshold).comp (continuous_apply 0))

/-- Unary connective measuring violation of a lower threshold. -/
def lowerViolation (threshold : RationalTruthValue) : Connective 1 :=
  ofContinuous (fun values ↦ TruthValue.lowerViolation threshold (values 0))
    ((TruthValue.continuous_lowerViolation threshold).comp (continuous_apply 0))

@[simp]
theorem upperViolation_apply (threshold : RationalTruthValue)
    (values : Fin 1 → TruthValue) :
    upperViolation threshold values =
      TruthValue.upperViolation threshold (values 0) :=
  rfl

@[simp]
theorem lowerViolation_apply (threshold : RationalTruthValue)
    (values : Fin 1 → TruthValue) :
    lowerViolation threshold values =
      TruthValue.lowerViolation threshold (values 0) :=
  rfl

end Connective

namespace FormulaCondition

/-- A formula whose value is exactly the violation of a rational condition. -/
def violationFormula {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (condition : FormulaCondition L domain) :
    Formula L domain :=
  match condition with
  | .upper formula threshold =>
      .connective (Connective.upperViolation threshold) (fun _ ↦ formula)
  | .lower formula threshold =>
      .connective (Connective.lowerViolation threshold) (fun _ ↦ formula)

@[simp]
theorem violationFormula_realize_eq_trueValue_iff
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (condition : FormulaCondition L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    condition.violationFormula.realize M assignment = trueValue ↔
      condition.SatisfiedBy M assignment := by
  cases condition <;> simp [violationFormula, SatisfiedBy]

/-- The reciprocal upper approximation to the violation of a condition. -/
def reciprocalApproximation {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (condition : FormulaCondition L domain)
    (n : ℕ) : FormulaCondition L domain :=
  upperReciprocal condition.violationFormula n

/-- Exact satisfaction implies every reciprocal violation approximation. -/
theorem reciprocalApproximation_satisfiedBy_of_satisfiedBy
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (condition : FormulaCondition L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain)
    (hsatisfied : condition.SatisfiedBy M assignment) (n : ℕ) :
    (condition.reciprocalApproximation n).SatisfiedBy M assignment := by
  have hzero : condition.violationFormula.realize M assignment = trueValue :=
    (condition.violationFormula_realize_eq_trueValue_iff M assignment).2 hsatisfied
  simp only [reciprocalApproximation, upperReciprocal, SatisfiedBy,
    reciprocalThreshold]
  rw [hzero, trueValue_coe]
  positivity

/-- Satisfying every reciprocal violation approximation forces the original
condition, including conditions at either endpoint. -/
theorem satisfiedBy_of_forall_reciprocalApproximation
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (condition : FormulaCondition L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain)
    (happrox : ∀ n,
      (condition.reciprocalApproximation n).SatisfiedBy M assignment) :
    condition.SatisfiedBy M assignment := by
  rw [← condition.violationFormula_realize_eq_trueValue_iff M assignment]
  rw [← exact_satisfiedBy_iff]
  exact exact_satisfiedBy_of_forall_upperReciprocal
    condition.violationFormula M assignment happrox

end FormulaCondition

namespace TupleVariableSource

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity} {sort : L.SortType}

/-- The term over parameter constants denoted by one typed source. -/
def termWithConstants
    (source : TupleVariableSource domain Parameters sort) :
    Term (L.withConstants Parameters) domain sort :=
  match source with
  | .variable objectVariable => .variable objectVariable.liftConstants
  | .parameter name => Term.namedConstant name

@[simp]
theorem realize_termWithConstants
    (source : TupleVariableSource domain Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (tuple : M.Assignment domain) :
    source.termWithConstants.realize (M.withConstants parameter) tuple =
      source.value M parameter tuple := by
  cases source with
  | «variable» objectVariable => cases objectVariable; rfl
  | parameter name => rfl

end TupleVariableSource

namespace ParameterizedFormulaCondition

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Replace a parameterized rational condition by the reciprocal upper
approximation to its nonnegative violation formula. -/
def reciprocalApproximation
    (condition : ParameterizedFormulaCondition L Parameters domain) (n : ℕ) :
    ParameterizedFormulaCondition L Parameters domain where
  formulaArity := condition.formulaArity
  formulaDomain := condition.formulaDomain
  source := condition.source
  condition := condition.condition.reciprocalApproximation n

@[simp]
theorem assignment_reciprocalApproximation
    (condition : ParameterizedFormulaCondition L Parameters domain) (n : ℕ)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (condition.reciprocalApproximation n).assignment M parameter tuple =
      condition.assignment M parameter tuple :=
  rfl

@[simp]
theorem reciprocalApproximation_reindexParameters
    {OtherParameters : L.SortType → Type y}
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort) (n : ℕ) :
    (condition.reindexParameters map).reciprocalApproximation n =
      (condition.reciprocalApproximation n).reindexParameters map :=
  rfl

/-- Exact satisfaction implies every reciprocal violation approximation. -/
theorem reciprocalApproximation_satisfiedBy_of_satisfiedBy
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain)
    (hsatisfied : condition.SatisfiedBy M parameter tuple) (n : ℕ) :
    (condition.reciprocalApproximation n).SatisfiedBy M parameter tuple := by
  apply FormulaCondition.reciprocalApproximation_satisfiedBy_of_satisfiedBy
  exact hsatisfied

/-- Satisfying all reciprocal violation approximations recovers the original
parameterized rational condition, including endpoint conditions. -/
theorem satisfiedBy_of_forall_reciprocalApproximation
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain)
    (happrox : ∀ n,
      (condition.reciprocalApproximation n).SatisfiedBy M parameter tuple) :
    condition.SatisfiedBy M parameter tuple := by
  apply FormulaCondition.satisfiedBy_of_forall_reciprocalApproximation
  exact happrox

/-- Substitute every typed source by the corresponding object variable or
named-constant term. -/
def sourceSubstitution
    (condition : ParameterizedFormulaCondition L Parameters domain) :
    Term.Substitution (L := L.withConstants Parameters)
      condition.formulaDomain domain
  | _, .ofIndex i => (condition.source i).termWithConstants

/-- The violation formula of a parameterized condition, expressed over the
object context in the language with names for all parameters. -/
def violationFormulaWithConstants
    (condition : ParameterizedFormulaCondition L Parameters domain) :
    Formula (L.withConstants Parameters) domain :=
  condition.condition.violationFormula.liftConstants.substitute
    condition.sourceSubstitution

@[simp]
theorem realize_violationFormulaWithConstants
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    condition.violationFormulaWithConstants.realize
        (M.withConstants parameter) tuple =
      condition.condition.violationFormula.realize M
        (condition.assignment M parameter tuple) := by
  rw [violationFormulaWithConstants, Formula.realize_substitute,
    Formula.realize_liftConstants]
  apply congrArg (condition.condition.violationFormula.realize M)
  funext i
  exact TupleVariableSource.realize_termWithConstants
    (condition.source i) M parameter tuple

/-- The maximum violation formula of a finite family of parameterized
conditions. -/
def finiteViolationFormula {conditionCount : ℕ}
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Formula (L.withConstants Parameters) domain :=
  .connective (Connective.finiteSup conditionCount)
    (fun i ↦ (conditions i).violationFormulaWithConstants)

/-- A tuple makes the finite maximum violation zero exactly when it satisfies
every condition in the family. -/
theorem finiteViolationFormula_realize_eq_trueValue_iff
    {conditionCount : ℕ}
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (finiteViolationFormula conditions).realize
        (M.withConstants parameter) tuple = trueValue ↔
      ∀ i, (conditions i).SatisfiedBy M parameter tuple := by
  simp only [finiteViolationFormula, Formula.realize,
    Connective.finiteSup_eq_trueValue_iff,
    realize_violationFormulaWithConstants,
    FormulaCondition.violationFormula_realize_eq_trueValue_iff,
    SatisfiedBy]

end ParameterizedFormulaCondition

end

end ContinuousLogic
