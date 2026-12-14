import ContinuousLogic.Elementary.Homogeneity
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma

/-!
# Iterated partial-elementary parameter extensions

This module gives the iterated finite-extension engine for BBHU Proposition
7.12.  Formula-value agreement on every finite tuple of parameter names is
the partial-elementary invariant: elementary equivalence of constant
expansions supplies it initially, and a pair of finite tuples with the same
parameterized type extends it by adjoining those coordinates as new names.

For saturation, a finite family of parameterized conditions is converted to
one base-language maximum-violation formula whose free context contains
exactly the genuine parameter occurrences.  Thus formula-value agreement
transfers the quantified infimum without dummy names or sortwise inhabitation
assumptions.  Reciprocal approximations then yield an iteratable exact
parameter extension.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y z q

open Cardinal
open scoped Classical

private theorem bridge_subst_symm_subst {A : Sort u} {first second : A}
    (motive : A → Sort v) (h : first = second) (value : motive second) :
    h ▸ (h.symm ▸ value) = value := by
  cases h
  rfl

private theorem bridge_lookup_map
    {L : Signature.{u, v, w}} {Names : L.SortType → Type x}
    {Carrier : L.SortType → Type y}
    {arity : ℕ} {domain : Context L arity}
    (map : ∀ sort, Names sort → Carrier sort)
    (names : Assignment Names domain) {sort : L.SortType}
    (var : Context.Variable domain sort) :
    var.lookup (fun i ↦ map _ (names i)) =
      map sort (var.lookup names) := by
  cases var
  rfl

/-- Two interpretations of typed names agree on every base-language formula
at every finite tuple of those names. -/
def ParameterInterpretationsHaveSameType
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort) : Prop :=
  ∀ {arity : ℕ} {domain : Context L arity} (formula : Formula L domain)
    (names : Assignment Parameters domain),
    formula.realize M (fun i ↦ source (domain i) (names i)) =
      formula.realize N (fun i ↦ target (domain i) (names i))

namespace ParameterInterpretationsHaveSameType

/-- Every parameter interpretation has the same type as itself. -/
theorem refl
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Prestructure.{u, v, w, x} L}
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    ParameterInterpretationsHaveSameType M M parameter parameter := by
  intro arity domain formula names
  rfl

/-- Formula-value agreement is symmetric. -/
theorem symm
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    (hsame : ParameterInterpretationsHaveSameType M N source target) :
    ParameterInterpretationsHaveSameType N M target source := by
  intro arity domain formula names
  exact (hsame formula names).symm

/-- Restrict formula-value agreement along any sortwise reindexing of names.
-/
theorem reindex
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {OtherParameters : L.SortType → Type q}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    (hsame : ParameterInterpretationsHaveSameType M N source target)
    (reindex : ∀ sort, OtherParameters sort → Parameters sort) :
    ParameterInterpretationsHaveSameType M N
      (fun sort name ↦ source sort (reindex sort name))
      (fun sort name ↦ target sort (reindex sort name)) := by
  intro arity domain formula names
  exact hsame formula (fun i ↦ reindex (domain i) (names i))

end ParameterInterpretationsHaveSameType

namespace ParameterInterpretationsElementarilyEquivalent

/-- Elementary equivalence of constant expansions implies agreement on every
base-language formula at named tuples. -/
theorem haveSameType
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    (hequivalent :
      ParameterInterpretationsElementarilyEquivalent M N source target) :
    ParameterInterpretationsHaveSameType M N source target := by
  intro arity domain formula names
  simpa only [Formula.sentenceValue_closeWithConstants] using
    hequivalent (formula.closeWithConstants names)

end ParameterInterpretationsElementarilyEquivalent

namespace ParameterizedTuplesHaveSameType

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Equal parameterized rational types force equality of the value of every
parameterized formula. -/
theorem formulaValue_eq
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    {sourceTuple : M.Assignment domain} {targetTuple : N.Assignment domain}
    (hsame : ParameterizedTuplesHaveSameType M N source target
      sourceTuple targetTuple)
    (formula : ParameterizedFormula L Parameters domain) :
    formula.formula.realize M
        (fun i ↦ formula.source i |>.value M source sourceTuple) =
      formula.formula.realize N
        (fun i ↦ formula.source i |>.value N target targetTuple) := by
  apply Subtype.ext
  apply le_antisymm
  · by_contra hle
    have hlt :
        (formula.formula.realize N
          (fun i ↦ formula.source i |>.value N target targetTuple) : ℝ) <
        (formula.formula.realize M
          (fun i ↦ formula.source i |>.value M source sourceTuple) : ℝ) :=
      lt_of_not_ge hle
    obtain ⟨q, hnq, hqm⟩ := exists_rat_btwn hlt
    let threshold : RationalTruthValue :=
      ⟨q, by
        constructor
        · exact_mod_cast
            (lt_of_le_of_lt
              (formula.formula.realize N
                (fun i ↦ formula.source i |>.value N target targetTuple)).property.1
              hnq).le
        · exact_mod_cast
            (lt_of_lt_of_le hqm
              (formula.formula.realize M
                (fun i ↦ formula.source i |>.value M source sourceTuple)).property.2).le⟩
    have hsource :
        (formula.condition (.lower formula.formula threshold)).SatisfiedBy
          M source sourceTuple := hqm.le
    have htarget :=
      (hsame (formula.condition (.lower formula.formula threshold))).1 hsource
    exact (not_le_of_gt hnq) htarget
  · by_contra hle
    have hlt :
        (formula.formula.realize M
          (fun i ↦ formula.source i |>.value M source sourceTuple) : ℝ) <
        (formula.formula.realize N
          (fun i ↦ formula.source i |>.value N target targetTuple) : ℝ) :=
      lt_of_not_ge hle
    obtain ⟨q, hmq, hqn⟩ := exists_rat_btwn hlt
    let threshold : RationalTruthValue :=
      ⟨q, by
        constructor
        · exact_mod_cast
            (lt_of_le_of_lt
              (formula.formula.realize M
                (fun i ↦ formula.source i |>.value M source sourceTuple)).property.1
              hmq).le
        · exact_mod_cast
            (lt_of_lt_of_le hqn
              (formula.formula.realize N
                (fun i ↦ formula.source i |>.value N target targetTuple)).property.2).le⟩
    have hsource :
        (formula.condition (.upper formula.formula threshold)).SatisfiedBy
          M source sourceTuple := hmq.le
    have htarget :=
      (hsame (formula.condition (.upper formula.formula threshold))).1 hsource
    exact (not_le_of_gt hqn) htarget

end ParameterizedTuplesHaveSameType

/-- Add finite tuple coordinates as new typed parameter names. -/
abbrev ExtendedParameters {L : Signature.{u, v, w}}
    (Parameters : L.SortType → Type z) {arity : ℕ}
    (domain : Context L arity) (sort : L.SortType) :=
  Parameters sort ⊕ Context.Variable domain sort

/-- The total family of intrinsically typed variables in a context is just
its finite index type. -/
def Context.sigmaVariableEquiv
    {L : Signature.{u, v, w}} {arity : ℕ} (domain : Context L arity) :
    (Σ sort, Context.Variable domain sort) ≃ Fin arity where
  toFun := fun ⟨_, Context.Variable.ofIndex index⟩ ↦ index
  invFun := fun index ↦ ⟨domain index, Context.Variable.ofIndex index⟩
  left_inv := by
    intro typedVariable
    rcases typedVariable with ⟨_, typedVariable⟩
    cases typedVariable with
    | ofIndex index => rfl
  right_inv := by
    intro _
    rfl

/-- Interpret old parameter names as before and new coordinate names by a
fixed tuple. -/
def extendParameterInterpretation
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Prestructure.{u, v, w, x} L} {arity : ℕ}
    {domain : Context L arity}
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    ∀ sort, ExtendedParameters Parameters domain sort → M.Carrier sort
  | sort, .inl name => parameter sort name
  | _, .inr var => var.lookup tuple

/-- Preserving the parameterized type of a finite tuple extends a
formula-value partial elementary map by those tuple coordinates. -/
theorem ParameterizedTuplesHaveSameType.extendParameters
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    {arity : ℕ} {domain : Context L arity}
    {sourceTuple : M.Assignment domain} {targetTuple : N.Assignment domain}
    (hsame : ParameterizedTuplesHaveSameType M N source target
      sourceTuple targetTuple) :
    ParameterInterpretationsHaveSameType M N
      (extendParameterInterpretation source sourceTuple)
      (extendParameterInterpretation target targetTuple) := by
  intro formulaArity formulaDomain formula names
  let parameterized : ParameterizedFormula L Parameters domain :=
    { formulaArity := formulaArity
      formulaDomain := formulaDomain
      source := fun i ↦
        match names i with
        | .inl name => .parameter name
        | .inr var => .variable var
      formula := formula }
  have hvalue := hsame.formulaValue_eq parameterized
  have hsourceAssignment :
      (fun i ↦ extendParameterInterpretation source sourceTuple
        (formulaDomain i) (names i)) =
      (fun i ↦ (parameterized.source i).value M source sourceTuple) := by
    funext i
    dsimp only [parameterized]
    cases names i <;> rfl
  have htargetAssignment :
      (fun i ↦ extendParameterInterpretation target targetTuple
        (formulaDomain i) (names i)) =
      (fun i ↦ (parameterized.source i).value N target targetTuple) := by
    funext i
    dsimp only [parameterized]
    cases names i <;> rfl
  rw [hsourceAssignment, htargetAssignment]
  exact hvalue

namespace ParameterizedFormulaCondition

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity conditionCount : ℕ} {domain : Context L arity}

/-- A formula-variable occurrence that is actually supplied by a named
parameter.  The subtype is finite even when the parameter family is not. -/
abbrev FiniteParameterOccurrence
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :=
  { occurrence : FiniteOccurrence conditions //
    ∃ name : Parameters
      ((conditions occurrence.1).formulaDomain occurrence.2),
      (conditions occurrence.1).source occurrence.2 = .parameter name }

/-- The parameter name carried by a parameter occurrence. -/
noncomputable def parameterOccurrenceName
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (occurrence : FiniteParameterOccurrence conditions) :
    Parameters ((conditions occurrence.1.1).formulaDomain occurrence.1.2) :=
  Classical.choose occurrence.2

theorem source_parameterOccurrenceName
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (occurrence : FiniteParameterOccurrence conditions) :
    (conditions occurrence.1.1).source occurrence.1.2 =
      .parameter (parameterOccurrenceName conditions occurrence) :=
  Classical.choose_spec occurrence.2

/-- Canonically enumerate the finitely many genuine parameter occurrences. -/
noncomputable def parameterOccurrenceEquiv
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    FiniteParameterOccurrence conditions ≃
      Fin (Fintype.card (FiniteParameterOccurrence conditions)) :=
  Fintype.equivFin _

/-- The finite context containing exactly the genuine parameter occurrences.
-/
noncomputable def parameterOccurrenceDomain
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Context L (Fintype.card (FiniteParameterOccurrence conditions)) :=
  fun index ↦
    let occurrence := (parameterOccurrenceEquiv conditions).symm index
    (conditions occurrence.1.1).formulaDomain occurrence.1.2

theorem parameterOccurrenceDomain_equiv_apply
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (occurrence : FiniteParameterOccurrence conditions) :
    parameterOccurrenceDomain conditions
        ((parameterOccurrenceEquiv conditions) occurrence) =
      (conditions occurrence.1.1).formulaDomain occurrence.1.2 := by
  change (conditions
    (((parameterOccurrenceEquiv conditions).symm
      ((parameterOccurrenceEquiv conditions) occurrence)).1.1)).formulaDomain
    (((parameterOccurrenceEquiv conditions).symm
      ((parameterOccurrenceEquiv conditions) occurrence)).1.2) = _
  rw [(parameterOccurrenceEquiv conditions).symm_apply_apply occurrence]

/-- The variable assigned to one genuine parameter occurrence. -/
noncomputable def parameterOccurrenceVariable
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (i : Fin conditionCount) (j : Fin (conditions i).formulaArity)
    (name : Parameters ((conditions i).formulaDomain j))
    (hsource : (conditions i).source j = .parameter name) :
    Context.Variable (parameterOccurrenceDomain conditions)
      ((conditions i).formulaDomain j) := by
  let occurrence : FiniteParameterOccurrence conditions :=
    ⟨⟨i, j⟩, ⟨name, hsource⟩⟩
  let index := parameterOccurrenceEquiv conditions occurrence
  have hsort := parameterOccurrenceDomain_equiv_apply conditions occurrence
  exact hsort ▸ Context.Variable.ofIndex index

/-- Transport a parameter occurrence's name to its enumerated context sort. -/
noncomputable def parameterOccurrenceNameValue
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (occurrence : FiniteParameterOccurrence conditions) :
    Parameters (parameterOccurrenceDomain conditions
      ((parameterOccurrenceEquiv conditions) occurrence)) :=
  (parameterOccurrenceDomain_equiv_apply conditions occurrence).symm ▸
    parameterOccurrenceName conditions occurrence

/-- The assignment of actual names to the parameter-occurrence context. -/
noncomputable def parameterOccurrenceNames
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Assignment Parameters (parameterOccurrenceDomain conditions) :=
  Equiv.piCongrLeft
    (fun index ↦ Parameters (parameterOccurrenceDomain conditions index))
    (parameterOccurrenceEquiv conditions)
    (parameterOccurrenceNameValue conditions)

@[simp]
theorem lookup_parameterOccurrenceVariable_names
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (i : Fin conditionCount) (j : Fin (conditions i).formulaArity)
    (name : Parameters ((conditions i).formulaDomain j))
    (hsource : (conditions i).source j = .parameter name) :
    Context.Variable.lookup (parameterOccurrenceNames conditions)
      (parameterOccurrenceVariable conditions i j name hsource) = name := by
  let occurrence : FiniteParameterOccurrence conditions :=
    ⟨⟨i, j⟩, ⟨name, hsource⟩⟩
  let index := parameterOccurrenceEquiv conditions occurrence
  have hsort := parameterOccurrenceDomain_equiv_apply conditions occurrence
  have hvar : parameterOccurrenceVariable conditions i j name hsource =
      hsort ▸ Context.Variable.ofIndex
        (L := L) index := by
    unfold parameterOccurrenceVariable
    rfl
  rw [hvar, Context.Variable.lookup_castSort]
  change hsort ▸ parameterOccurrenceNames conditions index = name
  have happly : parameterOccurrenceNames conditions index =
      parameterOccurrenceNameValue conditions occurrence := by
    exact Equiv.piCongrLeft_apply_apply
      (fun index ↦ Parameters (parameterOccurrenceDomain conditions index))
      (parameterOccurrenceEquiv conditions)
      (parameterOccurrenceNameValue conditions) occurrence
  rw [happly]
  change hsort ▸
      ((parameterOccurrenceDomain_equiv_apply conditions occurrence).symm ▸
        parameterOccurrenceName conditions occurrence) = name
  rw [show parameterOccurrenceDomain_equiv_apply conditions occurrence =
      hsort from Subsingleton.elim _ _]
  rw [bridge_subst_symm_subst]
  have hname : parameterOccurrenceName conditions occurrence = name := by
    have hchosen := source_parameterOccurrenceName conditions occurrence
    change (conditions i).source j =
      .parameter (parameterOccurrenceName conditions occurrence) at hchosen
    exact (TupleVariableSource.parameter.inj
      (hsource.symm.trans hchosen)).symm
  exact hname

/-- Substitute a condition into a context consisting of the object tuple
followed by exactly its family's genuine parameter occurrences. -/
noncomputable def parameterCommonSourceSubstitution
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (i : Fin conditionCount) :
    Term.Substitution (conditions i).formulaDomain
      (Context.prepend (Context.sorts domain)
        (parameterOccurrenceDomain conditions))
  | _, .ofIndex j =>
      match hsource : (conditions i).source j with
      | .variable objectVariable =>
          .variable (objectVariable.inSortsPrepend
            (suffix := parameterOccurrenceDomain conditions))
      | .parameter name =>
          .variable ((parameterOccurrenceVariable conditions i j name hsource)
            |>.prependSuffix (Context.sorts domain))

/-- The finite maximum-violation formula with only genuine parameter
occurrences left as a suffix context. -/
noncomputable def parameterCommonViolationFormula
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Formula L (Context.prepend (Context.sorts domain)
      (parameterOccurrenceDomain conditions)) :=
  .connective (Connective.finiteSup conditionCount) fun i ↦
    (conditions i).condition.violationFormula.substitute
      (parameterCommonSourceSubstitution conditions i)

/-- Interpret the parameter-occurrence suffix and prepend an object tuple. -/
noncomputable def parameterCommonAssignment
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    M.Assignment (Context.prepend (Context.sorts domain)
      (parameterOccurrenceDomain conditions)) :=
  Context.prependSortsAssignment M domain tuple
    (parameterOccurrenceDomain conditions)
    (fun i ↦ parameter _ (parameterOccurrenceNames conditions i))

@[simp]
theorem realize_parameterCommonSourceSubstitution
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) (i : Fin conditionCount)
    (j : Fin (conditions i).formulaArity) :
    ((parameterCommonSourceSubstitution conditions i) (.ofIndex j)).realize M
        (parameterCommonAssignment conditions M parameter tuple) =
      (conditions i).assignment M parameter tuple j := by
  simp only [parameterCommonSourceSubstitution]
  split
  next objectVariable hsource =>
    simp only [Term.realize_variable, parameterCommonAssignment]
    rw [Context.Variable.lookup_inSortsPrepend_prependSortsAssignment]
    simp only [assignment, hsource, TupleVariableSource.value]
  next name hsource =>
    simp only [Term.realize_variable, parameterCommonAssignment]
    rw [Context.Variable.lookup_prependSuffix_prependSortsAssignment]
    rw [bridge_lookup_map]
    rw [lookup_parameterOccurrenceVariable_names]
    simp only [assignment, hsource, TupleVariableSource.value]

@[simp]
theorem realize_parameterCommonViolationFormula
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (parameterCommonViolationFormula conditions).realize M
        (parameterCommonAssignment conditions M parameter tuple) =
      Connective.finiteSup conditionCount fun i ↦
        (conditions i).condition.violationFormula.realize M
          ((conditions i).assignment M parameter tuple) := by
  simp only [parameterCommonViolationFormula, Formula.realize,
    Formula.realize_substitute]
  apply congrArg (Connective.finiteSup conditionCount)
  funext i
  apply congrArg ((conditions i).condition.violationFormula.realize M)
  funext j
  exact realize_parameterCommonSourceSubstitution
    conditions M parameter tuple i j

/-- Bind the object tuple while retaining exactly the genuine parameter
occurrences as free variables. -/
noncomputable def parameterExistentialViolationFormula
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Formula L (parameterOccurrenceDomain conditions) :=
  (parameterCommonViolationFormula conditions).iInfList
    (Context.sorts domain) (parameterOccurrenceDomain conditions)

/-- An exact simultaneous witness makes the parameter-only existential
maximum-violation formula exactly true. -/
theorem parameterExistentialViolationFormula_eq_trueValue_of_satisfied
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy M parameter tuple) :
    (parameterExistentialViolationFormula conditions).realize M
        (fun i ↦ parameter _ (parameterOccurrenceNames conditions i)) =
      trueValue := by
  have hle := Formula.iInfList_realize_le
    (Context.sorts domain) (parameterOccurrenceDomain conditions)
    (parameterCommonViolationFormula conditions) M
    (parameterCommonAssignment conditions M parameter tuple)
  have hsuffix : Context.dropPrepend M (Context.sorts domain)
      (parameterCommonAssignment conditions M parameter tuple) =
        (fun i ↦ parameter _ (parameterOccurrenceNames conditions i)) := by
    simp only [parameterCommonAssignment,
      Context.dropPrepend_prependSortsAssignment]
  rw [hsuffix] at hle
  have hcommon : (parameterCommonViolationFormula conditions).realize M
      (parameterCommonAssignment conditions M parameter tuple) = trueValue := by
    rw [realize_parameterCommonViolationFormula,
      Connective.finiteSup_eq_trueValue_iff]
    intro i
    exact ((conditions i).condition.violationFormula_realize_eq_trueValue_iff
      M ((conditions i).assignment M parameter tuple)).2 (hsatisfied i)
  rw [hcommon] at hle
  exact le_antisymm hle bot_le

/-- Formula-value agreement on named tuples transfers finite reciprocal
condition witnesses. -/
theorem exists_forall_reciprocalApproximation_satisfiedBy_of_parameterSameType
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType M N source target)
    (sourceTuple : M.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy M source sourceTuple)
    (level : Fin conditionCount → ℕ) :
    ∃ targetTuple : N.Assignment domain, ∀ i,
      ((conditions i).reciprocalApproximation (level i)).SatisfiedBy N
        target targetTuple := by
  let existential := parameterExistentialViolationFormula conditions
  let names := parameterOccurrenceNames conditions
  have hsourceValue : existential.realize M
      (fun i ↦ source _ (names i)) = trueValue :=
    parameterExistentialViolationFormula_eq_trueValue_of_satisfied
      conditions M source sourceTuple hsatisfied
  have htargetValue : existential.realize N
      (fun i ↦ target _ (names i)) = trueValue := by
    rw [← hsame existential names]
    exact hsourceValue
  let maximumLevel : ℕ := Finset.univ.sup level
  let ε : ℝ := 1 / (maximumLevel + 1)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  obtain ⟨assignment, hsuffix, hassignment⟩ :=
    Formula.exists_realize_lt_iInfList_add
      (Context.sorts domain) (parameterOccurrenceDomain conditions)
      (parameterCommonViolationFormula conditions) N
      (fun i ↦ target _ (names i)) ε hε
  let targetTuple := Context.takeSortsPrepend N domain assignment
  have hreconstruct := Context.prependSortsAssignment_take_drop N
    domain (parameterOccurrenceDomain conditions) assignment
  rw [hsuffix] at hreconstruct
  have hcommon : parameterCommonAssignment conditions N target targetTuple =
      assignment := hreconstruct
  have htargetQuantified :
      ((parameterCommonViolationFormula conditions).iInfList
        (Context.sorts domain) (parameterOccurrenceDomain conditions)).realize N
          (fun i ↦ target _ (names i)) = trueValue := by
    simpa only [existential, parameterExistentialViolationFormula] using
      htargetValue
  rw [htargetQuantified, trueValue_coe, zero_add] at hassignment
  have hmaximum :
      ((Connective.finiteSup conditionCount fun j ↦
        (conditions j).condition.violationFormula.realize N
          ((conditions j).assignment N target targetTuple) : TruthValue) : ℝ) <
        ε := by
    rw [← realize_parameterCommonViolationFormula]
    rw [hcommon]
    exact hassignment
  refine ⟨targetTuple, fun i ↦ ?_⟩
  have hviolation :
      (((conditions i).condition.violationFormula.realize N
        ((conditions i).assignment N target targetTuple)) : ℝ) < ε := by
    apply lt_of_le_of_lt ?_ hmaximum
    exact_mod_cast Finset.le_sup
      (f := fun j ↦
        (conditions j).condition.violationFormula.realize N
          ((conditions j).assignment N target targetTuple))
      (Finset.mem_univ i)
  have hlevel : level i ≤ maximumLevel :=
    Finset.le_sup (f := level) (Finset.mem_univ i)
  have hdenominator :
      ((level i : ℝ) + 1) ≤ (maximumLevel : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hlevel 1
  have hreciprocal :
      1 / ((maximumLevel : ℝ) + 1) ≤ 1 / ((level i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hdenominator
  have hbound := hviolation.trans_le hreciprocal
  change ((conditions i).condition.reciprocalApproximation (level i)).SatisfiedBy
    N ((conditions i).assignment N target targetTuple)
  simpa only [
    FormulaCondition.reciprocalApproximation, FormulaCondition.upperReciprocal,
    FormulaCondition.SatisfiedBy, FormulaCondition.reciprocalThreshold,
    Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, ε] using hbound.le

end ParameterizedFormulaCondition

namespace TuplePartialType

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- The reciprocal closure of a complete tuple type is finitely satisfiable
under formula-value agreement of the parameter interpretations. -/
theorem reciprocalApproximationClosure_completeType_finitelySatisfiable_of_parameterSameType
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType M N source target)
    (sourceTuple : M.Assignment domain) :
    (reciprocalApproximationClosure
      (completeType M source sourceTuple)).FinitelySatisfiableIn N target := by
  classical
  intro fragment hfragment
  let IndexedCondition := { condition // condition ∈ fragment }
  let enumeration : Fin (Fintype.card IndexedCondition) ≃ IndexedCondition :=
    (Fintype.equivFin IndexedCondition).symm
  have hrepresentation (i : Fin (Fintype.card IndexedCondition)) :
      ∃ condition ∈ completeType M source sourceTuple, ∃ level,
        (enumeration i).1 = condition.reciprocalApproximation level :=
    hfragment (enumeration i).1 (enumeration i).2
  let condition (i : Fin (Fintype.card IndexedCondition)) :
      ParameterizedFormulaCondition L Parameters domain :=
    Classical.choose (hrepresentation i)
  have hcondition (i : Fin (Fintype.card IndexedCondition)) :
      condition i ∈ completeType M source sourceTuple :=
    (Classical.choose_spec (hrepresentation i)).1
  let level (i : Fin (Fintype.card IndexedCondition)) : ℕ :=
    Classical.choose (Classical.choose_spec (hrepresentation i)).2
  have henumeration (i : Fin (Fintype.card IndexedCondition)) :
      (enumeration i).1 = (condition i).reciprocalApproximation (level i) :=
    Classical.choose_spec (Classical.choose_spec (hrepresentation i)).2
  obtain ⟨targetTuple, htargetTuple⟩ :=
    ParameterizedFormulaCondition.exists_forall_reciprocalApproximation_satisfiedBy_of_parameterSameType
      condition source target hsame sourceTuple hcondition level
  refine ⟨targetTuple, ?_⟩
  intro approximation hmem
  let index : Fin (Fintype.card IndexedCondition) :=
    enumeration.symm ⟨approximation, hmem⟩
  have hindexed : enumeration index = ⟨approximation, hmem⟩ :=
    enumeration.apply_symm_apply ⟨approximation, hmem⟩
  have happroximation : approximation =
      (condition index).reciprocalApproximation (level index) := by
    have hvalue : (enumeration index).1 = approximation :=
      congrArg Subtype.val hindexed
    exact hvalue.symm.trans (henumeration index)
  rw [happroximation]
  exact htargetTuple index

end TuplePartialType

/-- Saturation transfers a prescribed finite source tuple across any pair of
parameter interpretations which already agree on all formula values. -/
theorem IsSaturated.exists_parameterizedTuple_sameType_of_parameterSameType
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    {Parameters : L.SortType → Type (max u v w y)}
    (hsaturated : IsSaturated N kappa)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < kappa)
    (hsame : ParameterInterpretationsHaveSameType M N source target)
    {arity : ℕ} {domain : Context L arity}
    (sourceTuple : M.Assignment domain) :
    ∃ targetTuple : N.Assignment domain,
      ParameterizedTuplesHaveSameType M N source target
        sourceTuple targetTuple := by
  let completeType := TuplePartialType.completeType M source sourceTuple
  let approximationType :=
    TuplePartialType.reciprocalApproximationClosure completeType
  have hfinite : approximationType.FinitelySatisfiableIn N target := by
    exact TuplePartialType.reciprocalApproximationClosure_completeType_finitelySatisfiable_of_parameterSameType
      source target hsame sourceTuple
  obtain ⟨targetTuple, htargetTuple⟩ :=
    hsaturated Parameters target hcard arity domain approximationType hfinite
  have hconditions : ∀ condition :
      ParameterizedFormulaCondition L Parameters domain,
      condition.SatisfiedBy M source sourceTuple →
        condition.SatisfiedBy N target targetTuple := by
    intro condition hcondition
    have hcomplete : condition ∈ completeType := hcondition
    exact TuplePartialType.realizedBy_of_realizedBy_reciprocalApproximationClosure
      htargetTuple condition hcomplete
  let htuple : ParameterizedTuplesHaveSameType M N source target
      sourceTuple targetTuple :=
    ParameterizedTuplesHaveSameType.of_satisfiedBy_imp hconditions
  exact ⟨targetTuple, htuple⟩

/-- Saturation extends every formula-value partial elementary parameter map
by a prescribed finite source tuple. -/
theorem IsSaturated.exists_parameterExtension
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    {Parameters : L.SortType → Type (max u v w y)}
    (hsaturated : IsSaturated N kappa)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < kappa)
    (hsame : ParameterInterpretationsHaveSameType M N source target)
    {arity : ℕ} {domain : Context L arity}
    (sourceTuple : M.Assignment domain) :
    ∃ targetTuple : N.Assignment domain,
      ParameterInterpretationsHaveSameType M N
        (extendParameterInterpretation source sourceTuple)
        (extendParameterInterpretation target targetTuple) := by
  obtain ⟨targetTuple, htuple⟩ :=
    hsaturated.exists_parameterizedTuple_sameType_of_parameterSameType
      source target hcard hsame sourceTuple
  exact ⟨targetTuple, htuple.extendParameters⟩

/-- Constant-expansion elementarity supplies the initial invariant for the
finite parameter-extension theorem. -/
theorem IsSaturated.exists_parameterExtension_of_elementarilyEquivalent
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    {Parameters : L.SortType → Type (max u v w y)}
    (hsaturated : IsSaturated N kappa)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < kappa)
    (hequivalent :
      ParameterInterpretationsElementarilyEquivalent M N source target)
    {arity : ℕ} {domain : Context L arity}
    (sourceTuple : M.Assignment domain) :
    ∃ targetTuple : N.Assignment domain,
      ParameterInterpretationsHaveSameType M N
        (extendParameterInterpretation source sourceTuple)
        (extendParameterInterpretation target targetTuple) :=
  hsaturated.exists_parameterExtension source target hcard
    hequivalent.haveSameType sourceTuple

/-- A target interpretation of every source element that preserves all
base-language formula values is an elementary embedding.  This is the final
packaging step after a transfinite parameter-extension construction. -/
def elementaryEmbeddingOfParameterSameType
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (N : Structure.{u, v, w, y} L)
    (target : ∀ sort, M.Carrier sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure (fun _ value ↦ value) target) :
    ElementaryEmbedding M.toPrestructure N.toPrestructure where
  toEmbedding :=
    { toFun := target
      isometry := by
        intro sort
        rw [isometry_iff_nndist_eq]
        intro left right
        let domain : Context L 2 := fun _ ↦ sort
        let names : Assignment M.Carrier domain :=
          fun i ↦ Fin.cases left (fun _ ↦ right) i
        let formula : Formula L domain :=
          .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
        have hvalue := hsame formula names
        have hnormalized :
            normalizedDistance M.toPrestructure sort left right =
              normalizedDistance N.toPrestructure sort
                (target sort left) (target sort right) := by
          simpa only [formula, names, Formula.realize, Term.realize,
            Context.Variable.lookup, Fin.cases_zero, Fin.cases_succ,
            domain] using hvalue
        exact (normalizedDistance_eq_iff_nndist_eq
          M.toPrestructure N.toPrestructure sort left right _ _).mp
            hnormalized |>.symm
      map_function := by
        intro arity domain codomain symbol arguments
        let extendedDomain : Context L (arity + 1) :=
          Context.cons codomain domain
        let names : Assignment M.Carrier extendedDomain :=
          Fin.cons (M.functionInterpretation symbol arguments) arguments
        let formula : Formula L extendedDomain :=
          .distance (.variable (.ofIndex 0))
            (.func symbol (fun i ↦ .variable (.ofIndex i.succ)))
        have hvalue := hsame formula names
        have hnormalized :
            normalizedDistance M.toPrestructure codomain
                (M.functionInterpretation symbol arguments)
                (M.functionInterpretation symbol arguments) =
              normalizedDistance N.toPrestructure codomain
                (target codomain (M.functionInterpretation symbol arguments))
                (N.functionInterpretation symbol
                  (fun i ↦ target (domain i) (arguments i))) := by
          simpa only [formula, names, Formula.realize, Term.realize,
            Context.Variable.lookup, Fin.cons_zero, Fin.cons_succ,
            extendedDomain, Context.cons_zero, Context.cons_succ] using hvalue
        have hdistance := (normalizedDistance_eq_iff_nndist_eq
          M.toPrestructure N.toPrestructure codomain
          (M.functionInterpretation symbol arguments)
          (M.functionInterpretation symbol arguments) _ _).mp hnormalized
        apply N.eq_of_nndist_eq_zero
        simpa only [nndist_self] using hdistance.symm
      map_predicate := by
        intro arity domain symbol arguments
        let variableTerms : ∀ i, Term L domain (domain i) :=
          fun i ↦ .variable (.ofIndex i)
        have hvalue := hsame (.predicate symbol variableTerms) arguments
        simpa only [Formula.realize, variableTerms, Term.realize,
          Context.Variable.lookup] using hvalue }
  map_formula := by
    intro arity domain formula assignment
    exact hsame formula assignment

end

end ContinuousLogic
