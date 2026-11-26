import ContinuousLogic.Syntax.FiniteQuantification
import ContinuousLogic.Elementary.ConditionApproximation

/-!
# Simultaneous elementary witnesses over finitely many parameters

This module replaces a finite family of conditions with parameters by one
base-language formula.  Consequently, an elementary embedding reflects an
exact simultaneous witness in the target to an arbitrarily accurate
simultaneous witness in the source, without invoking an expanded-language
elementarity theorem.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y z

private theorem subst_symm_subst {A : Sort u} {first second : A}
    (motive : A → Sort v) (h : first = second) (value : motive second) :
    h ▸ (h.symm ▸ value) = value := by
  cases h
  rfl

private theorem dependent_map_subst {A : Sort u} {first second : A}
    {First : A → Sort v} {Second : A → Sort w}
    (map : ∀ a, First a → Second a) (h : first = second)
    (value : First second) :
    map first (h.symm ▸ value) = h.symm ▸ map second value := by
  cases h
  rfl

namespace ParameterizedFormulaCondition

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity conditionCount : ℕ} {domain : Context L arity}

/-- One occurrence of a formula variable in a finite family of conditions. -/
abbrev FiniteOccurrence
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :=
  Σ i, Fin (conditions i).formulaArity

/-- The canonical finite enumeration of all formula-variable occurrences. -/
def occurrenceEquiv
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    FiniteOccurrence conditions ≃ Fin (Fintype.card (FiniteOccurrence conditions)) :=
  Fintype.equivFin _

/-- A context containing one variable for every formula-variable occurrence. -/
def occurrenceDomain
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Context L (Fintype.card (FiniteOccurrence conditions)) :=
  fun index ↦
    let occurrence := (occurrenceEquiv conditions).symm index
    (conditions occurrence.1).formulaDomain occurrence.2

theorem occurrenceDomain_equiv_apply
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (occurrence : FiniteOccurrence conditions) :
    occurrenceDomain conditions ((occurrenceEquiv conditions) occurrence) =
      (conditions occurrence.1).formulaDomain occurrence.2 := by
  change (conditions
    (((occurrenceEquiv conditions).symm
      ((occurrenceEquiv conditions) occurrence)).1)).formulaDomain
    (((occurrenceEquiv conditions).symm
      ((occurrenceEquiv conditions) occurrence)).2) = _
  rw [(occurrenceEquiv conditions).symm_apply_apply occurrence]

/-- The suffix variable corresponding to one formula-variable occurrence. -/
def occurrenceVariable
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (i : Fin conditionCount) (j : Fin (conditions i).formulaArity) :
    Context.Variable (occurrenceDomain conditions)
      ((conditions i).formulaDomain j) := by
  let occurrence : FiniteOccurrence conditions := ⟨i, j⟩
  let index := occurrenceEquiv conditions occurrence
  have hsort := occurrenceDomain_equiv_apply conditions occurrence
  exact hsort ▸ Context.Variable.ofIndex index

/-- The fixed value attached to one formula-variable occurrence.  Object
sources use an arbitrary fallback because their occurrence slots are unused;
parameter sources use the interpreted parameter. -/
def occurrenceSourceValue
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (occurrence : FiniteOccurrence conditions) :
    M.Carrier ((conditions occurrence.1).formulaDomain occurrence.2) :=
  match (conditions occurrence.1).source occurrence.2 with
  | .variable _ => fallback _
  | .parameter name => parameter _ name

/-- The value of one occurrence, transported to the enumerated occurrence
context. -/
def occurrenceValue
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (occurrence : FiniteOccurrence conditions) :
    M.Carrier (occurrenceDomain conditions
      ((occurrenceEquiv conditions) occurrence)) :=
  (occurrenceDomain_equiv_apply conditions occurrence).symm ▸
    occurrenceSourceValue conditions M parameter fallback occurrence

/-- Interpret each enumerated occurrence by its object/parameter source. -/
def occurrenceAssignment
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort) :
    M.Assignment (occurrenceDomain conditions) :=
  Equiv.piCongrLeft
    (fun index ↦ M.Carrier (occurrenceDomain conditions index))
    (occurrenceEquiv conditions)
    (occurrenceValue conditions M parameter fallback)

@[simp]
theorem lookup_occurrenceVariable_occurrenceAssignment
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort) (i : Fin conditionCount)
    (j : Fin (conditions i).formulaArity) :
    Context.Variable.lookup (occurrenceAssignment conditions M parameter fallback)
        (occurrenceVariable conditions i j) =
      occurrenceSourceValue conditions M parameter fallback ⟨i, j⟩ := by
  let occurrence : FiniteOccurrence conditions := ⟨i, j⟩
  let index := occurrenceEquiv conditions occurrence
  have hsort := occurrenceDomain_equiv_apply conditions occurrence
  have hvar : occurrenceVariable conditions i j =
      hsort ▸ Context.Variable.ofIndex
        (L := L) (Γ := occurrenceDomain conditions) index := by
    unfold occurrenceVariable
    rfl
  rw [hvar]
  have happly : occurrenceAssignment conditions M parameter fallback index =
      occurrenceValue conditions M parameter fallback occurrence := by
    exact Equiv.piCongrLeft_apply_apply
      (fun index ↦ M.Carrier (occurrenceDomain conditions index))
      (occurrenceEquiv conditions)
      (occurrenceValue conditions M parameter fallback) occurrence
  rw [Context.Variable.lookup_castSort]
  change hsort ▸ occurrenceAssignment conditions M parameter fallback index = _
  rw [happly]
  unfold occurrenceValue
  generalize_proofs hback
  rw [show hback = hsort.symm from Subsingleton.elim _ _]
  exact subst_symm_subst (fun sort ↦ M.Carrier sort) hsort _

theorem map_occurrenceAssignment
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort) :
    embedding.toEmbedding.mapAssignment
        (occurrenceAssignment conditions M parameter fallback) =
      occurrenceAssignment conditions N
        (fun sort name ↦ embedding sort (parameter sort name))
        (fun sort ↦ embedding sort (fallback sort)) := by
  funext index
  obtain ⟨occurrence, rfl⟩ := (occurrenceEquiv conditions).surjective index
  simp only [Embedding.mapAssignment]
  unfold occurrenceAssignment
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  unfold occurrenceValue
  rw [dependent_map_subst
    (map := fun sort value ↦ embedding sort value)
    (h := occurrenceDomain_equiv_apply conditions occurrence)
    (value := occurrenceSourceValue conditions M parameter fallback occurrence)]
  congr 1
  cases hsource : (conditions occurrence.1).source occurrence.2 <;>
    simp [occurrenceSourceValue, hsource]

/-- Substitute one condition into the common object-plus-occurrence context. -/
def commonSourceSubstitution
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (i : Fin conditionCount) :
    Term.Substitution (conditions i).formulaDomain
      (Context.prepend (Context.sorts domain) (occurrenceDomain conditions))
  | _, .ofIndex j =>
      match (conditions i).source j with
      | .variable objectVariable =>
          .variable (objectVariable.inSortsPrepend
            (suffix := occurrenceDomain conditions))
      | .parameter _ =>
          .variable ((occurrenceVariable conditions i j).prependSuffix
            (Context.sorts domain))

/-- One base-language formula measuring the maximum violation of the finite
family, with object variables first and occurrence parameters second. -/
def commonViolationFormula
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Formula L
      (Context.prepend (Context.sorts domain) (occurrenceDomain conditions)) :=
  .connective (Connective.finiteSup conditionCount) fun i ↦
    (conditions i).condition.violationFormula.substitute
      (commonSourceSubstitution conditions i)

/-- The common-context assignment built from an object tuple and all values
selected by the finite family of typed sources. -/
def commonAssignment
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (tuple : M.Assignment domain) :
    M.Assignment
      (Context.prepend (Context.sorts domain) (occurrenceDomain conditions)) :=
  Context.prependSortsAssignment M domain tuple (occurrenceDomain conditions)
    (occurrenceAssignment conditions M parameter fallback)

@[simp]
theorem realize_commonSourceSubstitution
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (tuple : M.Assignment domain) (i : Fin conditionCount)
    (j : Fin (conditions i).formulaArity) :
    ((commonSourceSubstitution conditions i) (.ofIndex j)).realize M
        (commonAssignment conditions M parameter fallback tuple) =
      (conditions i).assignment M parameter tuple j := by
  cases hsource : (conditions i).source j with
  | «variable» objectVariable =>
      simp only [commonSourceSubstitution, hsource,
        commonAssignment, assignment, TupleVariableSource.value]
      rw [Term.realize_variable]
      exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M
        domain tuple (occurrenceDomain conditions)
        (occurrenceAssignment conditions M parameter fallback) objectVariable
  | parameter name =>
      simp only [commonSourceSubstitution, hsource,
        commonAssignment, assignment, TupleVariableSource.value]
      rw [Term.realize_variable]
      rw [Context.Variable.lookup_prependSuffix_prependSortsAssignment]
      rw [lookup_occurrenceVariable_occurrenceAssignment]
      simp only [occurrenceSourceValue, hsource]

@[simp]
theorem realize_commonViolationFormula
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (tuple : M.Assignment domain) :
    (commonViolationFormula conditions).realize M
        (commonAssignment conditions M parameter fallback tuple) =
      Connective.finiteSup conditionCount fun i ↦
        (conditions i).condition.violationFormula.realize M
          ((conditions i).assignment M parameter tuple) := by
  simp only [commonViolationFormula, Formula.realize,
    Formula.realize_substitute]
  apply congrArg (Connective.finiteSup conditionCount)
  funext i
  apply congrArg ((conditions i).condition.violationFormula.realize M)
  funext j
  exact realize_commonSourceSubstitution conditions M parameter fallback tuple i j

theorem commonViolationFormula_realize_eq_trueValue_iff
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (tuple : M.Assignment domain) :
    (commonViolationFormula conditions).realize M
        (commonAssignment conditions M parameter fallback tuple) = trueValue ↔
      ∀ i, (conditions i).SatisfiedBy M parameter tuple := by
  rw [realize_commonViolationFormula,
    Connective.finiteSup_eq_trueValue_iff]
  constructor <;> intro h i
  · exact ((conditions i).condition.violationFormula_realize_eq_trueValue_iff
      M ((conditions i).assignment M parameter tuple)).mp (h i)
  · exact ((conditions i).condition.violationFormula_realize_eq_trueValue_iff
      M ((conditions i).assignment M parameter tuple)).mpr (h i)

/-- Bind the common object tuple while retaining the finite occurrence
parameters as free variables. -/
def existentialViolationFormula
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain) :
    Formula L (occurrenceDomain conditions) :=
  (commonViolationFormula conditions).iInfList
    (Context.sorts domain) (occurrenceDomain conditions)

theorem existentialViolationFormula_eq_trueValue_of_satisfied
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (tuple : M.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy M parameter tuple) :
    (existentialViolationFormula conditions).realize M
        (occurrenceAssignment conditions M parameter fallback) = trueValue := by
  have hle := Formula.iInfList_realize_le
    (Context.sorts domain) (occurrenceDomain conditions)
    (commonViolationFormula conditions) M
    (commonAssignment conditions M parameter fallback tuple)
  have hsuffix : Context.dropPrepend M (Context.sorts domain)
      (commonAssignment conditions M parameter fallback tuple) =
        occurrenceAssignment conditions M parameter fallback := by
    simp only [commonAssignment,
      Context.dropPrepend_prependSortsAssignment]
  rw [hsuffix] at hle
  have hcommon := (commonViolationFormula_realize_eq_trueValue_iff
    conditions M parameter fallback tuple).mpr hsatisfied
  rw [hcommon] at hle
  exact le_antisymm hle bot_le

/-- Elementarity turns an exact ambient witness for a finite parameterized
family into a source witness with arbitrarily small maximum violation. -/
theorem exists_maxViolation_lt_of_elementaryEmbedding
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (ambientTuple : N.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ tuple : M.Assignment domain,
      ((commonViolationFormula conditions).realize M
        (commonAssignment conditions M parameter fallback tuple) : ℝ) < ε := by
  let sourceOccurrence := occurrenceAssignment conditions M parameter fallback
  let targetOccurrence := occurrenceAssignment conditions N
    (fun sort name ↦ embedding sort (parameter sort name))
    (fun sort ↦ embedding sort (fallback sort))
  have htarget : (existentialViolationFormula conditions).realize N
      targetOccurrence = trueValue :=
    existentialViolationFormula_eq_trueValue_of_satisfied conditions N
      (fun sort name ↦ embedding sort (parameter sort name))
      (fun sort ↦ embedding sort (fallback sort)) ambientTuple hsatisfied
  have helementary := embedding.map_formula
    (existentialViolationFormula conditions) sourceOccurrence
  have hmap : embedding.toEmbedding.mapAssignment sourceOccurrence =
      targetOccurrence := by
    exact map_occurrenceAssignment conditions embedding parameter fallback
  rw [hmap, htarget] at helementary
  obtain ⟨assignment, hsuffix, hassignment⟩ :=
    Formula.exists_realize_lt_iInfList_add
      (Context.sorts domain) (occurrenceDomain conditions)
      (commonViolationFormula conditions) M sourceOccurrence ε hε
  let tuple := Context.takeSortsPrepend M domain assignment
  have hreconstruct := Context.prependSortsAssignment_take_drop M
    domain (occurrenceDomain conditions) assignment
  rw [hsuffix] at hreconstruct
  have hcommon : commonAssignment conditions M parameter fallback tuple =
      assignment := by
    exact hreconstruct
  refine ⟨tuple, ?_⟩
  rw [hcommon]
  have hquantified :
      (Formula.iInfList (Context.sorts domain) (occurrenceDomain conditions)
        (commonViolationFormula conditions)).realize M sourceOccurrence =
          trueValue := by
    simpa only [existentialViolationFormula] using helementary
  rw [hquantified] at hassignment
  simpa only [trueValue_coe, zero_add] using hassignment

/-- The coordinatewise form of
`exists_maxViolation_lt_of_elementaryEmbedding`: every member of the finite
family has violation below the same prescribed error. -/
theorem exists_forall_violation_lt_of_elementaryEmbedding
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (ambientTuple : N.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ tuple : M.Assignment domain, ∀ i,
      ((conditions i).condition.violationFormula.realize M
        ((conditions i).assignment M parameter tuple) : ℝ) < ε := by
  obtain ⟨tuple, hmaximum⟩ :=
    exists_maxViolation_lt_of_elementaryEmbedding conditions embedding
      parameter fallback ambientTuple hsatisfied ε hε
  refine ⟨tuple, fun i ↦ ?_⟩
  rw [realize_commonViolationFormula] at hmaximum
  apply lt_of_le_of_lt ?_ hmaximum
  exact_mod_cast Finset.le_sup
    (f := fun i ↦
      (conditions i).condition.violationFormula.realize M
        ((conditions i).assignment M parameter tuple))
    (Finset.mem_univ i)

/-- An exact target witness yields one source tuple satisfying independently
chosen reciprocal violation approximations for the whole finite family. -/
theorem exists_forall_reciprocalApproximation_satisfiedBy_of_elementaryEmbedding
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (fallback : ∀ sort, M.Carrier sort)
    (ambientTuple : N.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple)
    (level : Fin conditionCount → ℕ) :
    ∃ tuple : M.Assignment domain, ∀ i,
      ((conditions i).reciprocalApproximation (level i)).SatisfiedBy M
        parameter tuple := by
  let maximumLevel : ℕ := Finset.univ.sup level
  let ε : ℝ := 1 / (maximumLevel + 1)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  obtain ⟨tuple, htuple⟩ :=
    exists_forall_violation_lt_of_elementaryEmbedding conditions embedding
      parameter fallback ambientTuple hsatisfied ε hε
  refine ⟨tuple, fun i ↦ ?_⟩
  have hlevel : level i ≤ maximumLevel := by
    exact Finset.le_sup (f := level) (Finset.mem_univ i)
  have hdenominator :
      ((level i : ℝ) + 1) ≤ (maximumLevel : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hlevel 1
  have hreciprocal :
      1 / ((maximumLevel : ℝ) + 1) ≤ 1 / ((level i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hdenominator
  have hbound := (htuple i).trans_le hreciprocal
  change ((conditions i).condition.reciprocalApproximation (level i)).SatisfiedBy
    M ((conditions i).assignment M parameter tuple)
  simpa only [
    FormulaCondition.reciprocalApproximation, FormulaCondition.upperReciprocal,
    FormulaCondition.SatisfiedBy, FormulaCondition.reciprocalThreshold,
    Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, ε] using hbound.le

end ParameterizedFormulaCondition

end

end ContinuousLogic
