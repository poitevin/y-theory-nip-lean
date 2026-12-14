import ContinuousLogic.Types.DefinableClosure

/-!
# Definable parameter substitution and definable maps

This module proves the substitution/transitivity part of BBHU Proposition
10.10.  A guarded infimum shows that a predicate definable over `A` remains
definable after specializing one variable at a point of `dcl(A)`.  Iterating
this finite construction replaces every named formula parameter that is
itself definable over `A`.  Consequently `dcl` is idempotent and is closed
under definable functions, including all term interpretations.
-/

namespace ContinuousLogic

noncomputable section

open Set

universe u v w x z

private theorem lookup_dependent_map {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity}
    {First Second : L.SortType → Type*}
    (map : ∀ sort, First sort → Second sort)
    (names : Assignment First domain) {sort : L.SortType}
    (var : Context.Variable domain sort) :
    var.lookup (fun i ↦ map _ (names i)) = map sort (var.lookup names) := by
  cases var
  rfl

namespace Context.Renaming

/-- Include the singleton context as the head of an extended context. -/
def singletonToHead {L : Signature.{u, v, w}} {arity : ℕ}
  {domain : Context L arity} (sort : L.SortType) :
    Context.Renaming (Context.singleton sort) (Context.cons sort domain)
  | _, .ofIndex i => Fin.cases (.ofIndex 0) (fun j ↦ Fin.elim0 j) i

@[simp]
theorem pullAssignment_singletonToHead {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (tuple : M.Assignment (Context.cons sort domain)) :
    Context.Renaming.pullAssignment (singletonToHead sort) tuple =
      M.singletonAssignment sort (tuple 0) := by
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

end Context.Renaming

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Pull a definable predicate back along a typed variable renaming. -/
def reindexVariables (map : Context.Renaming domain otherDomain)
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    StructureDefinablePredicate L Parameters otherDomain M parameter where
  toFun := fun tuple ↦ predicate (map.pullAssignment tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      predicate.exists_formula_uniformly_close hε
    refine ⟨formula.reindexVariables map, fun tuple ↦ ?_⟩
    simpa using hformula (map.pullAssignment tuple)

@[simp]
theorem reindexVariables_apply
    (map : Context.Renaming domain otherDomain)
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment otherDomain) :
    predicate.reindexVariables map tuple = predicate (map.pullAssignment tuple) :=
  rfl

/-- Specialize the head variable of a definable predicate at a point whose
singleton distance predicate is definable over the same parameters. -/
def specializeHead {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons sort domain) M parameter)
    (point : M.Carrier sort)
    (pointPredicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (hpoint : pointPredicate.toFun =
      pointDistancePredicate M sort point) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦ predicate (Fin.cons point tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    have hquarter : 0 < ε / 4 := by positivity
    obtain ⟨δ, hδ, hcontinuous⟩ := Metric.uniformContinuous_iff.mp
      predicate.uniformContinuous (ε / 4) hquarter
    have hbound : 0 < (L.metricBound sort : ℝ) := by
      exact_mod_cast L.metricBound_pos sort
    let η : ℝ := δ / (L.metricBound sort : ℝ)
    have hη : 0 < η := div_pos hδ hbound
    let headDistance := pointPredicate.reindexVariables
      (Context.Renaming.singletonToHead (domain := domain) sort)
    let penalty := StructureDefinablePredicate.applyConnective
      (Connective.clampedAffine 0 (1 / η))
      (fun _ : Fin 1 ↦ headDistance)
    let guarded := StructureDefinablePredicate.applyConnective
      Connective.binaryMax ![predicate, penalty]
    let localized := guarded.iInf
    obtain ⟨formula, hformula⟩ :=
      localized.exists_formula_uniformly_close hquarter
    refine ⟨formula, fun tuple ↦ ?_⟩
    have hlocalized_le : localized tuple ≤ predicate (Fin.cons point tuple) := by
      change (⨅ value : M.Carrier sort,
        (predicate (Fin.cons value tuple) ⊔
          Set.projIcc 0 1 zero_le_one
            (0 + (1 / η) *
              (pointPredicate
                (Context.Renaming.pullAssignment
                  (Context.Renaming.singletonToHead (domain := domain) sort)
                  (Fin.cons value tuple)) : ℝ)))) ≤ _
      apply iInf_le_of_le point
      rw [Context.Renaming.pullAssignment_singletonToHead]
      simp only [Fin.cons_zero]
      rw [congrFun hpoint (M.singletonAssignment sort point)]
      change predicate (Fin.cons point tuple) ⊔
          Set.projIcc 0 1 zero_le_one
            (0 + (1 / η) *
              (normalizedDistance M sort point point : ℝ)) ≤ _
      have hzero : normalizedDistance M sort point point = trueValue := by
        apply Subtype.ext
        simp [normalizedDistance_coe]
      rw [hzero]
      simp [Set.projIcc]
    have hpoint_le : (predicate (Fin.cons point tuple) : ℝ) ≤
        (localized tuple : ℝ) + ε / 4 := by
      change (predicate (Fin.cons point tuple) : ℝ) ≤
        (↑(⨅ value : M.Carrier sort,
          (predicate (Fin.cons value tuple) ⊔
            Set.projIcc 0 1 zero_le_one
              (0 + (1 / η) *
                (pointPredicate
                  (Context.Renaming.pullAssignment
                    (Context.Renaming.singletonToHead (domain := domain) sort)
                    (Fin.cons value tuple)) : ℝ)))) : ℝ) + ε / 4
      rw [Set.Icc.coe_iInf zero_le_one]
      rw [← sub_le_iff_le_add]
      apply le_ciInf
      intro value
      rw [Context.Renaming.pullAssignment_singletonToHead]
      simp only [Fin.cons_zero]
      rw [congrFun hpoint (M.singletonAssignment sort value)]
      change (predicate (Fin.cons point tuple) : ℝ) - ε / 4 ≤
        ↑(predicate (Fin.cons value tuple) ⊔
          Set.projIcc 0 1 zero_le_one
            (0 + (1 / η) *
              (normalizedDistance M sort value point : ℝ)))
      by_cases hnear : dist value point < δ
      · have htuple : dist (Fin.cons value tuple :
            M.Assignment (Context.cons sort domain))
            (Fin.cons point tuple) < δ := by
          rw [dist_pi_lt_iff hδ]
          intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact hnear
          · change dist (tuple j) (tuple j) < δ
            simpa only [dist_self] using hδ
        have hvalue := hcontinuous htuple
        have hlower : (predicate (Fin.cons point tuple) : ℝ) - ε / 4 ≤
            (predicate (Fin.cons value tuple) : ℝ) := by
          have hvalueReal :
              |(predicate (Fin.cons value tuple) : ℝ) -
                (predicate (Fin.cons point tuple) : ℝ)| < ε / 4 := by
            simpa only [Real.dist_eq] using hvalue
          rw [abs_lt] at hvalueReal
          linarith [hvalueReal.1]
        exact hlower.trans (show
          (predicate (Fin.cons value tuple) : ℝ) ≤
            ↑(predicate (Fin.cons value tuple) ⊔
              Set.projIcc 0 1 zero_le_one
                (0 + (1 / η) *
                  (normalizedDistance M sort value point : ℝ))) from by
            exact_mod_cast le_sup_left)
      · have hfar : η ≤ (normalizedDistance M sort value point : ℝ) := by
          change η ≤ dist value point / (L.metricBound sort : ℝ)
          dsimp [η]
          apply (div_le_div_iff_of_pos_right hbound).2
          exact le_of_not_gt hnear
        have hpenalty : (Set.projIcc 0 1 zero_le_one
            (0 + (1 / η) *
              (normalizedDistance M sort value point : ℝ)) : ℝ) = 1 := by
          change max 0 (min 1 (0 + (1 / η) *
            (normalizedDistance M sort value point : ℝ))) = 1
          have hone : 1 ≤ 0 + (1 / η) *
              (normalizedDistance M sort value point : ℝ) := by
            simp only [zero_add]
            calc
              1 = (1 / η) * η := by field_simp
              _ ≤ (1 / η) *
                  (normalizedDistance M sort value point : ℝ) :=
                mul_le_mul_of_nonneg_left hfar (by positivity)
          rw [min_eq_left hone, max_eq_right zero_le_one]
        change (predicate (Fin.cons point tuple) : ℝ) - ε / 4 ≤
          max (predicate (Fin.cons value tuple) : ℝ)
            (Set.projIcc 0 1 zero_le_one
              (0 + (1 / η) *
                (normalizedDistance M sort value point : ℝ)) : ℝ)
        rw [hpenalty]
        rw [max_eq_right (predicate (Fin.cons value tuple)).property.2]
        linarith [(predicate (Fin.cons point tuple)).property.2]
    have hlocalized : dist (localized tuple)
        (predicate (Fin.cons point tuple)) ≤ ε / 4 := by
      change |(localized tuple : ℝ) -
        (predicate (Fin.cons point tuple) : ℝ)| ≤ ε / 4
      rw [abs_sub_le_iff]
      constructor
      · apply sub_le_iff_le_add.mpr
        exact (show (localized tuple : ℝ) ≤
          (predicate (Fin.cons point tuple) : ℝ) by
            exact_mod_cast hlocalized_le) |>.trans <| by linarith
      · apply sub_le_iff_le_add.mpr
        linarith
    exact (dist_triangle _ (localized tuple) _).trans_lt <| by
      linarith [hformula tuple]

end StructureDefinablePredicate

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L}
  {A : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}

/-- A predicate definable over `A` remains definable after specializing its
head variable at a point of `dcl(A)`. -/
theorem specializeHead {sort : L.SortType}
    {predicate : M.toPrestructure.Assignment (Context.cons sort domain) →
      TruthValue}
    (hpredicate : IsDefinablePredicateOver M.toPrestructure A
      (Context.cons sort domain) predicate)
    (point : M.Carrier sort) (hpoint : point ∈ definableClosure M A sort) :
    IsDefinablePredicateOver M.toPrestructure A domain
      (fun tuple ↦ predicate (Fin.cons point tuple)) := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  obtain ⟨pointDefinable, hpointDefinable⟩ := hpoint
  refine ⟨definable.specializeHead point pointDefinable hpointDefinable, ?_⟩
  funext tuple
  exact congrFun hdefinable (Fin.cons point tuple)

/-- Specialize a finite prepended tuple of variables at points from
`dcl(A)`. -/
theorem specializePrepend {suffixArity : ℕ}
    (suffix : Context L suffixArity) :
    ∀ {tupleArity : ℕ} (tupleDomain : Context L tupleArity)
      (tuple : M.toPrestructure.Assignment tupleDomain),
      (∀ i, tuple i ∈ definableClosure M A (tupleDomain i)) →
      ∀ {predicate : M.toPrestructure.Assignment
          (Context.prepend (Context.sorts tupleDomain) suffix) → TruthValue},
        IsDefinablePredicateOver M.toPrestructure A
            (Context.prepend (Context.sorts tupleDomain) suffix) predicate →
          IsDefinablePredicateOver M.toPrestructure A suffix
            (fun suffixTuple ↦ predicate
              (Context.prependSortsAssignment M.toPrestructure tupleDomain
                tuple suffix suffixTuple)) := by
  intro tupleArity
  induction tupleArity with
  | zero =>
      intro tupleDomain tuple htuple predicate hpredicate
      simpa [Context.sorts, Context.prepend,
        Context.prependSortsAssignment] using hpredicate
  | succ tupleArity induction =>
      intro tupleDomain tuple htuple predicate hpredicate
      let tailDomain : Context L tupleArity := fun i ↦ tupleDomain i.succ
      let tailTuple : M.toPrestructure.Assignment tailDomain :=
        fun i ↦ tuple i.succ
      have hhead := specializeHead hpredicate (tuple 0) (htuple 0)
      have htail : ∀ i, tailTuple i ∈
          definableClosure M A (tailDomain i) := fun i ↦ htuple i.succ
      have hresult := induction tailDomain tailTuple htail hhead
      simpa [Context.sorts, Context.prepend,
        Context.prependSortsAssignment, tailDomain, tailTuple] using hresult

end IsDefinablePredicateOver

namespace Context

/-- Taking the prepended coordinates after concatenating assignments recovers
the first assignment. -/
theorem takeSortsPrepend_prependSortsAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L) :
    ∀ {arity : ℕ} (domain : Context L arity)
      (assignment : M.Assignment domain)
      {suffixArity : ℕ} (suffix : Context L suffixArity)
      (suffixAssignment : M.Assignment suffix),
      takeSortsPrepend M domain
          (prependSortsAssignment M domain assignment suffix suffixAssignment) =
        assignment := by
  intro arity
  induction arity with
  | zero =>
      intro domain assignment suffixArity suffix suffixAssignment
      funext i
      exact Fin.elim0 i
  | succ arity induction =>
      intro domain assignment suffixArity suffix suffixAssignment
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
          exact congrFun (induction (fun j ↦ domain j.succ)
            (fun j ↦ assignment j.succ) suffix suffixAssignment) i

end Context

namespace Context.Renaming

/-- Include a context as the prepended block before a suffix. -/
def inSortsPrepend {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity}
    {suffixArity : ℕ} {suffix : Context L suffixArity} :
    Context.Renaming domain
      (Context.prepend (Context.sorts domain) suffix) :=
  fun var ↦ var.inSortsPrepend

end Context.Renaming

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Regard a formula in the object context as a parameterized formula using
no named parameters. -/
def ofObjectFormula (formula : Formula L domain) :
    ParameterizedFormula L Parameters domain where
  formulaArity := arity
  formulaDomain := domain
  source := fun i ↦ .variable (.ofIndex i)
  formula := formula

@[simp]
theorem value_ofObjectFormula (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (ofObjectFormula (Parameters := Parameters) formula).value M parameter tuple =
      formula.realize M tuple := by
  unfold value assignment ofObjectFormula
  congr 1

/-- Regard one parameterized formula as a singleton family of exact
conditions in order to reuse the canonical finite parameter-occurrence
enumeration. -/
def singletonExactFamily (formula : ParameterizedFormula L Parameters domain) :
    Fin 1 → ParameterizedFormulaCondition L Parameters domain :=
  fun _ ↦ formula.exact

open scoped Classical in
/-- The finite context containing one variable for every genuine named
parameter occurrence of a formula. -/
noncomputable def parameterVariableDomain
    (formula : ParameterizedFormula L Parameters domain) : Context L
      (Fintype.card (ParameterizedFormulaCondition.FiniteParameterOccurrence
        (singletonExactFamily formula))) :=
  ParameterizedFormulaCondition.parameterOccurrenceDomain
    (singletonExactFamily formula)

/-- Replace every named-parameter occurrence by its corresponding variable
in a prepended parameter-occurrence block, while retaining the original
object context as the suffix. -/
noncomputable def parameterVariableTerm
    (formula : ParameterizedFormula L Parameters domain)
    (j : Fin formula.formulaArity) :
    Term L (Context.prepend
      (Context.sorts (parameterVariableDomain formula)) domain)
      (formula.formulaDomain j) :=
  match hsource : formula.source j with
  | .variable objectVariable =>
      .variable (objectVariable.prependSuffix
        (Context.sorts (parameterVariableDomain formula)))
  | .parameter name =>
      let conditions := singletonExactFamily formula
      let occurrenceVariable :=
        ParameterizedFormulaCondition.parameterOccurrenceVariable
          conditions 0 j name hsource
      .variable (occurrenceVariable.inSortsPrepend (suffix := domain))

noncomputable def parameterVariableSubstitution
    (formula : ParameterizedFormula L Parameters domain) :
    Term.Substitution formula.formulaDomain (Context.prepend
      (Context.sorts (parameterVariableDomain formula)) domain)
  | _, .ofIndex j => parameterVariableTerm formula j

@[simp]
theorem parameterVariableSubstitution_variable
    (formula : ParameterizedFormula L Parameters domain)
    (j : Fin formula.formulaArity)
    (objectVariable : Context.Variable domain (formula.formulaDomain j))
    (hsource : formula.source j = .variable objectVariable) :
    parameterVariableSubstitution formula (.ofIndex j) =
      .variable (objectVariable.prependSuffix
        (Context.sorts (parameterVariableDomain formula))) := by
  change parameterVariableTerm formula j = _
  unfold parameterVariableTerm
  split
  next actual hactual =>
    have heq : actual = objectVariable :=
      TupleVariableSource.variable.inj (hactual.symm.trans hsource)
    subst actual
    rfl
  next actual hactual =>
    cases hactual.symm.trans hsource

@[simp]
theorem parameterVariableSubstitution_parameter
    (formula : ParameterizedFormula L Parameters domain)
    (j : Fin formula.formulaArity)
    (name : Parameters (formula.formulaDomain j))
    (hsource : formula.source j = .parameter name) :
    parameterVariableSubstitution formula (.ofIndex j) =
      .variable
        ((ParameterizedFormulaCondition.parameterOccurrenceVariable
          (singletonExactFamily formula) 0 j name hsource).inSortsPrepend
            (suffix := domain)) := by
  change parameterVariableTerm formula j = _
  unfold parameterVariableTerm
  split
  next actual hactual =>
    cases hactual.symm.trans hsource
  next actual hactual =>
    have heq : actual = name :=
      TupleVariableSource.parameter.inj (hactual.symm.trans hsource)
    subst actual
    congr 2

/-- The base-language formula obtained from the parameter-variable
substitution. -/
noncomputable def parameterVariableFormula
    (formula : ParameterizedFormula L Parameters domain) :
    Formula L (Context.prepend
      (Context.sorts (parameterVariableDomain formula)) domain) :=
  formula.formula.substitute (parameterVariableSubstitution formula)

/-- The actual parameter values in the canonical parameter-variable context.
-/
noncomputable def parameterVariableAssignment
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    M.Assignment (parameterVariableDomain formula) :=
  fun i ↦ parameter _
    (ParameterizedFormulaCondition.parameterOccurrenceNames
      (singletonExactFamily formula) i)

@[simp]
theorem realize_parameterVariableFormula
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (parameterVariableFormula formula).realize M
        (Context.prependSortsAssignment M
          (parameterVariableDomain formula)
          (parameterVariableAssignment formula M parameter) domain tuple) =
      formula.value M parameter tuple := by
  unfold parameterVariableFormula
  rw [Formula.realize_substitute]
  unfold value assignment
  apply congrArg (formula.formula.realize M)
  funext j
  change ((parameterVariableSubstitution formula) (.ofIndex j)).realize M
      (Context.prependSortsAssignment M
        (parameterVariableDomain formula)
        (parameterVariableAssignment formula M parameter) domain tuple) = _
  cases hsource : formula.source j with
  | «variable» objectVariable =>
    rw [parameterVariableSubstitution_variable formula j objectVariable hsource]
    rw [Term.realize_variable]
    rw [Context.Variable.lookup_prependSuffix_prependSortsAssignment]
    simp only [TupleVariableSource.value]
  | parameter name =>
    rw [parameterVariableSubstitution_parameter formula j name hsource]
    rw [Term.realize_variable]
    simp only [TupleVariableSource.value]
    unfold parameterVariableAssignment parameterVariableDomain
    calc
      Context.Variable.lookup
          (Context.prependSortsAssignment M
            (ParameterizedFormulaCondition.parameterOccurrenceDomain
              (singletonExactFamily formula))
            (fun i ↦ parameter _
              (ParameterizedFormulaCondition.parameterOccurrenceNames
                (singletonExactFamily formula) i)) domain tuple)
          ((ParameterizedFormulaCondition.parameterOccurrenceVariable
            (singletonExactFamily formula) 0 j name hsource).inSortsPrepend
              (suffix := domain)) =
        Context.Variable.lookup
          (fun i ↦ parameter _
            (ParameterizedFormulaCondition.parameterOccurrenceNames
              (singletonExactFamily formula) i))
          (ParameterizedFormulaCondition.parameterOccurrenceVariable
            (singletonExactFamily formula) 0 j name hsource) :=
        Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
          M
          (ParameterizedFormulaCondition.parameterOccurrenceDomain
            (singletonExactFamily formula))
          (fun i ↦ parameter _
            (ParameterizedFormulaCondition.parameterOccurrenceNames
              (singletonExactFamily formula) i)) domain tuple
          (ParameterizedFormulaCondition.parameterOccurrenceVariable
            (singletonExactFamily formula) 0 j name hsource)
      _ = parameter _ name := by
        rw [lookup_dependent_map parameter
          (ParameterizedFormulaCondition.parameterOccurrenceNames
            (singletonExactFamily formula))]
        rw [ParameterizedFormulaCondition.lookup_parameterOccurrenceVariable_names]
        change parameter (formula.formulaDomain j) name = _
        rfl

end ParameterizedFormula

/-- A formula whose named parameters are all in `dcl(A)` defines a predicate
over `A`. -/
theorem ParameterizedFormula.isDefinablePredicateOver_of_parameters_mem_dcl
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)}
    {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L Parameters domain)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (hparameter : ∀ sort name,
      parameter sort name ∈ definableClosure M A sort) :
    IsDefinablePredicateOver M.toPrestructure A domain
      (formula.value M.toPrestructure parameter) := by
  let parameterDomain := formula.parameterVariableDomain
  let parameterTuple := formula.parameterVariableAssignment
    M.toPrestructure parameter
  let objectFormula := formula.parameterVariableFormula
  have hparameterTuple : ∀ i, parameterTuple i ∈
      definableClosure M A (parameterDomain i) := by
    intro i
    exact hparameter _
      (ParameterizedFormulaCondition.parameterOccurrenceNames
        (formula.singletonExactFamily) i)
  have hobject : IsDefinablePredicateOver M.toPrestructure A
      (Context.prepend (Context.sorts parameterDomain) domain)
      (objectFormula.realize M.toPrestructure) := by
    let parameterized : ParameterizedFormula L (fun sort ↦ A sort)
        (Context.prepend (Context.sorts parameterDomain) domain) :=
      ParameterizedFormula.ofObjectFormula objectFormula
    refine ⟨StructureDefinablePredicate.ofFormula
        (M := M.toPrestructure) (parameter := fun _ name ↦ name.1)
        parameterized, ?_⟩
    funext assignment
    exact ParameterizedFormula.value_ofObjectFormula objectFormula
      M.toPrestructure (fun _ name ↦ name.1) assignment
  have hspecialized := IsDefinablePredicateOver.specializePrepend
    (M := M) (A := A) domain parameterDomain parameterTuple
      hparameterTuple hobject
  simpa only [parameterDomain, parameterTuple, objectFormula,
    ParameterizedFormula.realize_parameterVariableFormula] using hspecialized

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L}
  {A B : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}
  {predicate : M.toPrestructure.Assignment domain → TruthValue}

/-- Substitution of definable parameters: if every allowed `B`-parameter is
in `dcl(A)`, every predicate definable over `B` is definable over `A`. -/
theorem of_parameters_mem_definableClosure
    (hparameters : ∀ sort, B sort ⊆ definableClosure M A sort)
    (hpredicate : IsDefinablePredicateOver M.toPrestructure B domain predicate) :
    IsDefinablePredicateOver M.toPrestructure A domain predicate := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  refine ⟨{
    toFun := predicate
    exists_formula_uniformly_close := ?_ }, rfl⟩
  intro ε hε
  obtain ⟨formulaB, hformulaB⟩ :=
    definable.exists_formula_uniformly_close (half_pos hε)
  have hformulaDefinable :=
    formulaB.isDefinablePredicateOver_of_parameters_mem_dcl
      (M := M) (A := A)
      (fun (sort : L.SortType) (name : B sort) ↦ name.1)
      (fun (sort : L.SortType) (name : B sort) ↦
        hparameters sort name.property)
  obtain ⟨formulaPredicate, hformulaPredicate⟩ := hformulaDefinable
  obtain ⟨formulaA, hformulaA⟩ :=
    formulaPredicate.exists_formula_uniformly_close (half_pos hε)
  refine ⟨formulaA, fun tuple ↦ ?_⟩
  have hmiddle : formulaPredicate tuple =
      formulaB.value M.toPrestructure
        (fun (sort : L.SortType) (name : B sort) ↦ name.1) tuple :=
    congrFun hformulaPredicate tuple
  have htarget : definable tuple = predicate tuple :=
    congrFun hdefinable tuple
  calc
    dist (formulaA.value M.toPrestructure
        (fun (sort : L.SortType) (name : A sort) ↦ name.1) tuple)
        (predicate tuple) ≤
      dist (formulaA.value M.toPrestructure
          (fun (sort : L.SortType) (name : A sort) ↦ name.1) tuple)
          (formulaPredicate tuple) +
        dist (formulaPredicate tuple) (predicate tuple) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      gcongr
      · exact hformulaA tuple
      · rw [hmiddle, ← htarget]
        exact hformulaB tuple
    _ = ε := by ring

end IsDefinablePredicateOver

/-- If every `A`-parameter is definable over `B`, then `dcl(A) ⊆ dcl(B)`.
This is the substitution/transitivity clause of BBHU Proposition 10.10. -/
theorem definableClosure_mono_of_subset_definableClosure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ definableClosure M B sort)
    (sort : L.SortType) :
    definableClosure M A sort ⊆ definableClosure M B sort := by
  intro point hpoint
  exact IsDefinablePredicateOver.of_parameters_mem_definableClosure hAB hpoint

/-- Definable closure is idempotent. -/
@[simp]
theorem definableClosure_idempotent
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    definableClosure M (fun sort ↦ definableClosure M A sort) sort =
      definableClosure M A sort := by
  apply Set.Subset.antisymm
  · exact definableClosure_mono_of_subset_definableClosure M
      (fun _ ↦ Set.Subset.rfl) sort
  · exact definableClosure_mono M
      (fun parameterSort ↦ subset_definableClosure M A parameterSort) sort

namespace Term

variable {L : Signature.{u, v, w}}
  {arity : ℕ} {domain : Context L arity} {codomain : L.SortType}

/-- The formula measuring distance from one output variable to a term in the
prepended input variables. -/
def graphDistanceFormula (term : Term L domain codomain) :
    Formula L
      (Context.prepend (Context.sorts domain) (Context.singleton codomain)) :=
  .distance
    (.variable ((Context.Variable.ofIndex
      (L := L) (Γ := Context.singleton codomain) 0).prependSuffix
        (Context.sorts domain)))
    (term.rename (Context.Renaming.inSortsPrepend
      (suffix := Context.singleton codomain)))

end Term

/-- The normalized graph-distance predicate of a many-sorted function, with
the input tuple prepended to one output variable. -/
def functionDistancePredicate {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    {arity : ℕ} (domain : Context L arity) (codomain : L.SortType)
    (function : M.Assignment domain → M.Carrier codomain) :
    M.Assignment
        (Context.prepend (Context.sorts domain) (Context.singleton codomain)) →
      TruthValue :=
  fun assignment ↦ normalizedDistance M codomain
    ((Context.dropPrepend M (Context.sorts domain) assignment) 0)
    (function (Context.takeSortsPrepend M domain assignment))

/-- A many-sorted function is definable over `A` when its normalized
graph-distance predicate is definable over `A`. -/
def IsDefinableFunctionOver {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity) (codomain : L.SortType)
    (function : M.toPrestructure.Assignment domain → M.Carrier codomain) : Prop :=
  IsDefinablePredicateOver M.toPrestructure A
    (Context.prepend (Context.sorts domain) (Context.singleton codomain))
    (functionDistancePredicate M.toPrestructure domain codomain function)

/-- Every term interpretation is a parameter-free definable function, hence
is definable over every parameter family. -/
theorem Term.isDefinableFunctionOver
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} {domain : Context L arity} {codomain : L.SortType}
    (term : Term L domain codomain) :
    IsDefinableFunctionOver M A domain codomain (term.realize M.toPrestructure) := by
  let graph := term.graphDistanceFormula
  let parameterized : ParameterizedFormula L (fun sort ↦ A sort)
      (Context.prepend (Context.sorts domain) (Context.singleton codomain)) :=
    ParameterizedFormula.ofObjectFormula graph
  refine ⟨StructureDefinablePredicate.ofFormula
      (M := M.toPrestructure) (parameter := fun _ name ↦ name.1)
      parameterized, ?_⟩
  funext assignment
  change graph.realize M.toPrestructure assignment =
    functionDistancePredicate M.toPrestructure domain codomain
      (term.realize M.toPrestructure) assignment
  have hreconstruct := Context.prependSortsAssignment_take_drop
    M.toPrestructure domain (Context.singleton codomain) assignment
  have hterm :
      (term.rename (Context.Renaming.inSortsPrepend
        (suffix := Context.singleton codomain))).realize M.toPrestructure
          (Context.prependSortsAssignment M.toPrestructure domain
            (Context.takeSortsPrepend M.toPrestructure domain assignment)
            (Context.singleton codomain)
            (Context.dropPrepend M.toPrestructure
              (Context.sorts domain) assignment)) =
        term.realize M.toPrestructure
          (Context.takeSortsPrepend M.toPrestructure domain assignment) := by
    rw [term.realize_rename]
    congr 1
    funext i
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M.toPrestructure domain
        (Context.takeSortsPrepend M.toPrestructure domain assignment)
        (Context.singleton codomain)
        (Context.dropPrepend M.toPrestructure (Context.sorts domain) assignment)
        (.ofIndex i)
  rw [← hreconstruct]
  simp only [graph, graphDistanceFormula, Formula.realize,
    Term.realize_variable,
    Context.Variable.lookup_prependSuffix_prependSortsAssignment,
    Context.dropPrepend_prependSortsAssignment,
    Context.takeSortsPrepend_prependSortsAssignment,
    functionDistancePredicate]
  exact congrArg (fun value ↦ normalizedDistance M.toPrestructure codomain
    (Context.dropPrepend M.toPrestructure (Context.sorts domain) assignment 0)
    value) hterm

/-- A definable function sends tuples from `dcl(A)` back into `dcl(A)`. -/
theorem IsDefinableFunctionOver.map_mem_definableClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)}
    {arity : ℕ} {domain : Context L arity} {codomain : L.SortType}
    {function : M.toPrestructure.Assignment domain → M.Carrier codomain}
    (hfunction : IsDefinableFunctionOver M A domain codomain function)
    (tuple : M.toPrestructure.Assignment domain)
    (htuple : ∀ i, tuple i ∈ definableClosure M A (domain i)) :
    function tuple ∈ definableClosure M A codomain := by
  have hspecialized := IsDefinablePredicateOver.specializePrepend
    (M := M) (A := A) (Context.singleton codomain) domain tuple htuple hfunction
  change IsDefinableElementOver M A (function tuple)
  simpa only [functionDistancePredicate,
    Context.dropPrepend_prependSortsAssignment,
    Context.takeSortsPrepend_prependSortsAssignment,
    Prestructure.singletonAssignment_zero,
    pointDistancePredicate] using hspecialized

/-- Definable closure is closed under evaluation of every term. -/
theorem Term.realize_mem_definableClosure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} {domain : Context L arity} {codomain : L.SortType}
    (term : Term L domain codomain)
    (tuple : M.toPrestructure.Assignment domain)
    (htuple : ∀ i, tuple i ∈ definableClosure M A (domain i)) :
    term.realize M.toPrestructure tuple ∈
      definableClosure M A codomain :=
  IsDefinableFunctionOver.map_mem_definableClosure
    (term.isDefinableFunctionOver M A) tuple htuple

end
end ContinuousLogic
