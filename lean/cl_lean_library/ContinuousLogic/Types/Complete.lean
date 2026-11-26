import ContinuousLogic.Elementary.ParameterExtension

/-!
# Complete finite-tuple profiles

A complete profile records the truth value of every base-language formula
whose finitely many variables are explicitly sourced from either a fixed
object tuple or a named parameter.  This is the formula-value presentation of
a BBHU complete type and is definitionally independent of any chosen monster
model.

This module contains the semantic profile and parameter-reindexing layer.  The
logic topology and the resulting complete type spaces are defined in
`ContinuousLogic.Types.Topology`.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y z q

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Reindex every named parameter occurring in a formula. -/
def reindexParameters {OtherParameters : L.SortType → Type q}
    (formula : ParameterizedFormula L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort) :
    ParameterizedFormula L OtherParameters domain where
  formulaArity := formula.formulaArity
  formulaDomain := formula.formulaDomain
  source := fun i ↦ (formula.source i).reindexParameters map
  formula := formula.formula

/-- The assignment selected by an object tuple and a parameter
interpretation. -/
def assignment (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) : M.Assignment formula.formulaDomain :=
  fun i ↦ (formula.source i).value M parameter tuple

@[simp]
theorem assignment_reindexParameters
    {OtherParameters : L.SortType → Type q}
    (formula : ParameterizedFormula L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, OtherParameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (formula.reindexParameters map).assignment M parameter tuple =
      formula.assignment M
        (fun sort name ↦ parameter sort (map sort name)) tuple := by
  funext i
  exact TupleVariableSource.value_reindexParameters
    (formula.source i) map M parameter tuple

/-- Evaluate a parameterized formula at an object tuple. -/
def value (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) : TruthValue :=
  formula.formula.realize M (formula.assignment M parameter tuple)

@[simp]
theorem value_reindexParameters
    {OtherParameters : L.SortType → Type q}
    (formula : ParameterizedFormula L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, OtherParameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (formula.reindexParameters map).value M parameter tuple =
      formula.value M
        (fun sort name ↦ parameter sort (map sort name)) tuple := by
  unfold value
  change formula.formula.realize M
      ((formula.reindexParameters map).assignment M parameter tuple) =
    formula.formula.realize M
      (formula.assignment M
        (fun sort name ↦ parameter sort (map sort name)) tuple)
  rw [assignment_reindexParameters]

end ParameterizedFormula

/-- A complete finite-tuple profile is the truth value of every parameterized
formula in one fixed object context. -/
abbrev CompleteTypeProfile (L : Signature.{u, v, w})
    (Parameters : L.SortType → Type z) {arity : ℕ}
    (domain : Context L arity) :=
  ParameterizedFormula L Parameters domain → TruthValue

/-- The complete profile realized by a tuple in a prestructure. -/
def realizedCompleteTypeProfile
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) : CompleteTypeProfile L Parameters domain :=
  fun formula ↦ formula.value M parameter tuple

@[simp]
theorem realizedCompleteTypeProfile_apply
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain)
    (formula : ParameterizedFormula L Parameters domain) :
    realizedCompleteTypeProfile M parameter tuple formula =
      formula.value M parameter tuple :=
  rfl

/-- Two realized complete profiles are equal exactly when the tuples have the
same complete parameterized type. -/
theorem realizedCompleteTypeProfile_eq_iff
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    {sourceTuple : M.Assignment domain} {targetTuple : N.Assignment domain} :
    realizedCompleteTypeProfile M source sourceTuple =
        realizedCompleteTypeProfile N target targetTuple ↔
      ParameterizedTuplesHaveSameType M N source target
        sourceTuple targetTuple := by
  constructor
  · intro hprofiles condition
    rcases condition with
      ⟨formulaArity, formulaDomain, variableSource, condition⟩
    cases condition with
    | upper formula threshold =>
        let parameterized : ParameterizedFormula L Parameters domain :=
          ⟨formulaArity, formulaDomain, variableSource, formula⟩
        have hvalue := congrFun hprofiles parameterized
        change formula.realize M
            (fun i ↦ (variableSource i).value M source sourceTuple) =
          formula.realize N
            (fun i ↦ (variableSource i).value N target targetTuple) at hvalue
        change
          ((formula.realize M
              (fun i ↦ (variableSource i).value M source sourceTuple) : ℝ) ≤
              ((threshold : ℚ) : ℝ)) ↔
            ((formula.realize N
              (fun i ↦ (variableSource i).value N target targetTuple) : ℝ) ≤
              ((threshold : ℚ) : ℝ))
        rw [hvalue]
    | lower formula threshold =>
        let parameterized : ParameterizedFormula L Parameters domain :=
          ⟨formulaArity, formulaDomain, variableSource, formula⟩
        have hvalue := congrFun hprofiles parameterized
        change formula.realize M
            (fun i ↦ (variableSource i).value M source sourceTuple) =
          formula.realize N
            (fun i ↦ (variableSource i).value N target targetTuple) at hvalue
        change
          (((threshold : ℚ) : ℝ) ≤
            (formula.realize M
              (fun i ↦ (variableSource i).value M source sourceTuple) : ℝ)) ↔
            (((threshold : ℚ) : ℝ) ≤
              (formula.realize N
                (fun i ↦ (variableSource i).value N target targetTuple) : ℝ))
        rw [hvalue]
  · intro hsame
    funext formula
    exact hsame.formulaValue_eq formula

namespace CompleteTypeProfile

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- The rational-condition presentation determined by a complete profile.
This is the BBHU presentation of the same data: an upper or lower rational
condition belongs to the type exactly when its inequality holds at the
corresponding formula coordinate. -/
def conditionType (profile : CompleteTypeProfile L Parameters domain) :
    TuplePartialType L Parameters domain :=
  { condition |
    match condition.condition with
    | .upper formula threshold =>
        let parameterized : ParameterizedFormula L Parameters domain :=
          ⟨condition.formulaArity, condition.formulaDomain,
            condition.source, formula⟩
        (profile parameterized : ℝ) ≤ ((threshold : ℚ) : ℝ)
    | .lower formula threshold =>
        let parameterized : ParameterizedFormula L Parameters domain :=
          ⟨condition.formulaArity, condition.formulaDomain,
            condition.source, formula⟩
        ((threshold : ℚ) : ℝ) ≤ (profile parameterized : ℝ) }

/-- On a realized profile, the rational-condition presentation is exactly
the ordinary complete parameterized type of the realizing tuple. -/
@[simp]
theorem conditionType_realizedCompleteTypeProfile
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    conditionType (realizedCompleteTypeProfile M parameter tuple) =
      TuplePartialType.completeType M parameter tuple := by
  ext condition
  rcases condition with ⟨formulaArity, formulaDomain, source, condition⟩
  cases condition <;> rfl

/-- Rational upper and lower conditions determine every truth-value
coordinate of a complete profile.  Thus the formula-value and BBHU
rational-condition presentations carry exactly the same information. -/
theorem conditionType_injective :
    Function.Injective
      (conditionType : CompleteTypeProfile L Parameters domain →
        TuplePartialType L Parameters domain) := by
  intro first second htypes
  funext formula
  apply Subtype.ext
  apply le_antisymm
  · by_contra hle
    have hlt : (second formula : ℝ) < (first formula : ℝ) :=
      lt_of_not_ge hle
    obtain ⟨q, hsecond, hfirst⟩ := exists_rat_btwn hlt
    let threshold : RationalTruthValue :=
      ⟨q, by
        constructor
        · exact_mod_cast
            (lt_of_le_of_lt (second formula).property.1 hsecond).le
        · exact_mod_cast
            (lt_of_lt_of_le hfirst (first formula).property.2).le⟩
    let condition : ParameterizedFormulaCondition L Parameters domain :=
      formula.condition (.lower formula.formula threshold)
    have hmember : condition ∈ conditionType first := hfirst.le
    have hmember' : condition ∈ conditionType second := by
      rw [← htypes]
      exact hmember
    exact (not_le_of_gt hsecond) hmember'
  · by_contra hle
    have hlt : (first formula : ℝ) < (second formula : ℝ) :=
      lt_of_not_ge hle
    obtain ⟨q, hfirst, hsecond⟩ := exists_rat_btwn hlt
    let threshold : RationalTruthValue :=
      ⟨q, by
        constructor
        · exact_mod_cast
            (lt_of_le_of_lt (first formula).property.1 hfirst).le
        · exact_mod_cast
            (lt_of_lt_of_le hsecond (second formula).property.2).le⟩
    let condition : ParameterizedFormulaCondition L Parameters domain :=
      formula.condition (.upper formula.formula threshold)
    have hmember : condition ∈ conditionType first := hfirst.le
    have hmember' : condition ∈ conditionType second := by
      rw [← htypes]
      exact hmember
    exact (not_le_of_gt hsecond) hmember'

/-- Restrict a complete profile along a sortwise map of parameter names. -/
def restrictParameters {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort) :
    CompleteTypeProfile L Parameters domain →
      CompleteTypeProfile L SmallParameters domain :=
  fun profile formula ↦ profile (formula.reindexParameters map)

@[simp]
theorem restrictParameters_realizedCompleteTypeProfile
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    restrictParameters (L := L) (domain := domain) map
        (realizedCompleteTypeProfile M parameter tuple) =
      realizedCompleteTypeProfile M
        (fun sort name ↦ parameter sort (map sort name)) tuple := by
  funext formula
  exact formula.value_reindexParameters map M parameter tuple

end CompleteTypeProfile

end

end ContinuousLogic
