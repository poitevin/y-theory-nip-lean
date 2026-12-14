import ContinuousLogic.Types.DefinableElementaryExtension

/-!
# Countable support of definable predicates

This file extracts an explicit countable many-sorted parameter support from
the formula approximations of a definable predicate. Each approximating
formula contributes only its finitely many genuine parameter occurrences, so
the union is countable without any countability assumption on the language or
the ambient parameter family.
-/

namespace ContinuousLogic

noncomputable section

open Set Filter
open scoped Classical Topology

universe u v w x z

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- One interpreted name from the canonical finite parameter-occurrence
context of a formula, bundled with its sort. -/
noncomputable def interpretedParameterOccurrence
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (index : Fin (Fintype.card
      (ParameterizedFormulaCondition.FiniteParameterOccurrence
        (formula.singletonExactFamily)))) :
    Σ sort, M.Carrier sort :=
  ⟨formula.parameterVariableDomain index,
    formula.parameterVariableAssignment M parameter index⟩

/-- The sortwise set of interpreted values of all genuine parameter
occurrences of one formula. -/
def interpretedParameterSupport
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (sort : L.SortType) : Set (M.Carrier sort) :=
  { value | (Sigma.mk sort value) ∈
      Set.range (formula.interpretedParameterOccurrence M parameter) }

theorem parameterVariableAssignment_mem_interpretedParameterSupport
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (index : Fin (Fintype.card
      (ParameterizedFormulaCondition.FiniteParameterOccurrence
        (formula.singletonExactFamily)))) :
    formula.parameterVariableAssignment M parameter index ∈
      formula.interpretedParameterSupport M parameter
        (formula.parameterVariableDomain index) :=
  ⟨index, rfl⟩

/-- Every interpreted support point is the value of a genuine parameter name
of the formula. -/
theorem interpretedParameterSupport_subset_range
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (sort : L.SortType) :
    formula.interpretedParameterSupport M parameter sort ⊆
      Set.range (parameter sort) := by
  intro value hvalue
  obtain ⟨index, hindex⟩ := hvalue
  change formula.interpretedParameterOccurrence M parameter index =
    ⟨sort, value⟩ at hindex
  cases hindex
  exact ⟨ParameterizedFormulaCondition.parameterOccurrenceNames
    formula.singletonExactFamily index, rfl⟩

/-- The total many-sorted formula support is the subtype of the finite range
of interpreted occurrences. -/
def totalInterpretedParameterSupportEquiv
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    (Σ sort, formula.interpretedParameterSupport M parameter sort) ≃
      { name : Σ sort, M.Carrier sort // name ∈
        Set.range (formula.interpretedParameterOccurrence M parameter) } where
  toFun name := ⟨⟨name.1, name.2.1⟩, name.2.2⟩
  invFun name := ⟨name.1.1, ⟨name.1.2, name.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- One formula uses only finitely many interpreted parameters across all
sorts. -/
theorem finite_total_interpretedParameterSupport
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Finite (Σ sort, formula.interpretedParameterSupport M parameter sort) := by
  apply (formula.totalInterpretedParameterSupportEquiv M parameter).finite_iff.mpr
  exact (Set.finite_range
    (formula.interpretedParameterOccurrence M parameter)).to_subtype

/-- One formula uses only countably many interpreted parameters across all
sorts. -/
theorem countable_total_interpretedParameterSupport
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Countable (Σ sort, formula.interpretedParameterSupport M parameter sort) :=
  @Finite.to_countable _ (formula.finite_total_interpretedParameterSupport
    M parameter)

/-- Every interpreted formula is definable over the finite set of parameter
values that genuinely occur in it. -/
theorem isDefinablePredicateOver_interpretedParameterSupport
    (formula : ParameterizedFormula L Parameters domain)
    (M : Structure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    IsDefinablePredicateOver M.toPrestructure
      (formula.interpretedParameterSupport M.toPrestructure parameter) domain
      (formula.value M.toPrestructure parameter) := by
  let parameterDomain := formula.parameterVariableDomain
  let parameterTuple := formula.parameterVariableAssignment
    M.toPrestructure parameter
  let support := formula.interpretedParameterSupport
    M.toPrestructure parameter
  let objectFormula := formula.parameterVariableFormula
  have hparameterTuple : ∀ i, parameterTuple i ∈
      definableClosure M support (parameterDomain i) := by
    intro i
    exact subset_definableClosure M support (parameterDomain i)
      (formula.parameterVariableAssignment_mem_interpretedParameterSupport
        M.toPrestructure parameter i)
  have hobject : IsDefinablePredicateOver M.toPrestructure support
      (Context.prepend (Context.sorts parameterDomain) domain)
      (objectFormula.realize M.toPrestructure) := by
    let parameterized : ParameterizedFormula L (fun sort ↦ support sort)
        (Context.prepend (Context.sorts parameterDomain) domain) :=
      ParameterizedFormula.ofObjectFormula objectFormula
    refine ⟨StructureDefinablePredicate.ofFormula
        (M := M.toPrestructure) (parameter := fun _ name ↦ name.1)
        parameterized, ?_⟩
    funext assignment
    exact ParameterizedFormula.value_ofObjectFormula objectFormula
      M.toPrestructure (fun _ name ↦ name.1) assignment
  have hspecialized := IsDefinablePredicateOver.specializePrepend
    (M := M) (A := support) domain parameterDomain parameterTuple
      hparameterTuple hobject
  simpa only [parameterDomain, parameterTuple, support, objectFormula,
    ParameterizedFormula.realize_parameterVariableFormula] using hspecialized

end ParameterizedFormula

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Error scale for the formula sequence used to extract countable support. -/
def supportApproximationError (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem supportApproximationError_pos (n : ℕ) :
    0 < supportApproximationError n := by
  unfold supportApproximationError
  positivity

theorem supportApproximationError_tendsto_zero :
    Tendsto supportApproximationError atTop (nhds 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- A deterministic formula sequence uniformly converging to a structure
definable predicate. -/
noncomputable def supportApproximationFormula
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) : ParameterizedFormula L Parameters domain :=
  Classical.choose
    (predicate.exists_formula_uniformly_close
      (supportApproximationError_pos n))

theorem supportApproximationFormula_close
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) (tuple : M.Assignment domain) :
    dist ((supportApproximationFormula predicate n).value M parameter tuple)
      (predicate tuple) < supportApproximationError n :=
  Classical.choose_spec
    (predicate.exists_formula_uniformly_close
      (supportApproximationError_pos n)) tuple

/-- An occurrence index in the countable sequence of finite formula
supports. -/
abbrev CountableParameterOccurrence
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :=
  Σ n : ℕ, Fin (Fintype.card
    (ParameterizedFormulaCondition.FiniteParameterOccurrence
      ((supportApproximationFormula predicate n).singletonExactFamily)))

/-- The interpreted parameter value carried by one occurrence in the
countable approximation sequence. -/
noncomputable def countableParameterOccurrenceValue
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (occurrence : CountableParameterOccurrence predicate) :
    Σ sort, M.Carrier sort :=
  ParameterizedFormula.interpretedParameterOccurrence
    (supportApproximationFormula predicate occurrence.1)
      M parameter occurrence.2

/-- The canonical sortwise countable parameter support of a structure
definable predicate. -/
def countableParameterSupport
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (sort : L.SortType) : Set (M.Carrier sort) :=
  { value | (Sigma.mk sort value) ∈
      Set.range (countableParameterOccurrenceValue predicate) }

/-- The total support family is equivalent to the subtype of the countable
range of interpreted occurrences. -/
def totalCountableParameterSupportEquiv
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    (Σ sort, predicate.countableParameterSupport sort) ≃
      { name : Σ sort, M.Carrier sort // name ∈
        Set.range (countableParameterOccurrenceValue predicate) } where
  toFun name := ⟨⟨name.1, name.2.1⟩, name.2.2⟩
  invFun name := ⟨name.1.1, ⟨name.1.2, name.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The canonical support is countable across all sorts, even if the sort
family and ambient parameter family are uncountable. -/
theorem countable_total_countableParameterSupport
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    Countable (Σ sort, predicate.countableParameterSupport sort) := by
  apply predicate.totalCountableParameterSupportEquiv.countable_iff.mpr
  exact (Set.countable_range
    (countableParameterOccurrenceValue predicate)).to_subtype

/-- Every support point is the interpretation of an actual parameter name. -/
theorem countableParameterSupport_subset_range
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (sort : L.SortType) :
    predicate.countableParameterSupport sort ⊆ Set.range (parameter sort) := by
  intro value hvalue
  obtain ⟨occurrence, hoccurrence⟩ := hvalue
  rcases occurrence with ⟨n, index⟩
  exact ParameterizedFormula.interpretedParameterSupport_subset_range
    (supportApproximationFormula predicate n) M parameter sort
      ⟨index, hoccurrence⟩

/-- The finite interpreted support of every approximation formula lies in the
canonical countable support. -/
theorem interpretedParameterSupport_supportApproximationFormula_subset
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) (sort : L.SortType) :
    (supportApproximationFormula predicate n).interpretedParameterSupport
        M parameter sort ⊆
      predicate.countableParameterSupport sort := by
  intro value hvalue
  obtain ⟨index, hindex⟩ := hvalue
  exact ⟨⟨n, index⟩, by
    simpa only [countableParameterOccurrenceValue] using hindex⟩

end StructureDefinablePredicate

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Structure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- A structure definable predicate is definable over its canonical
countable support. -/
theorem isDefinablePredicateOver_countableParameterSupport
    (predicate : StructureDefinablePredicate L Parameters domain
      M.toPrestructure parameter) :
    IsDefinablePredicateOver M.toPrestructure
      predicate.countableParameterSupport domain predicate := by
  refine ⟨{
    toFun := predicate.toFun
    exists_formula_uniformly_close := ?_ }, rfl⟩
  intro ε hε
  have heventually : ∀ᶠ n : ℕ in atTop,
      supportApproximationError n < ε / 2 :=
    (tendsto_order.1 supportApproximationError_tendsto_zero).2
      (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 heventually
  let formula := supportApproximationFormula predicate N
  have hformulaFinite :=
    formula.isDefinablePredicateOver_interpretedParameterSupport M parameter
  have hformula : IsDefinablePredicateOver M.toPrestructure
      predicate.countableParameterSupport domain
      (formula.value M.toPrestructure parameter) :=
    IsDefinablePredicateOver.mono
      (predicate.interpretedParameterSupport_supportApproximationFormula_subset
        N) hformulaFinite
  obtain ⟨formulaPredicate, hformulaPredicate⟩ := hformula
  obtain ⟨supportedFormula, hsupportedFormula⟩ :=
    formulaPredicate.exists_formula_uniformly_close (half_pos hε)
  refine ⟨supportedFormula, fun tuple ↦ ?_⟩
  have hmiddle : formulaPredicate tuple =
      formula.value M.toPrestructure parameter tuple :=
    congrFun hformulaPredicate tuple
  calc
    dist (supportedFormula.value M.toPrestructure
        (fun _ name ↦ name.1) tuple) (predicate tuple) ≤
      dist (supportedFormula.value M.toPrestructure
          (fun _ name ↦ name.1) tuple) (formulaPredicate tuple) +
        dist (formulaPredicate tuple) (predicate tuple) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      gcongr
      · exact hsupportedFormula tuple
      · rw [hmiddle]
        exact (supportApproximationFormula_close predicate N tuple).trans_le
          (hN N le_rfl).le
    _ = ε := by ring

end StructureDefinablePredicate

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L}
  {A : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}
  {predicate : M.toPrestructure.Assignment domain → TruthValue}

/-- Every predicate definable over `A` is already definable over a
many-sorted subset of `A` whose total parameter type is countable. -/
theorem exists_countable_subset
    (hpredicate : IsDefinablePredicateOver M.toPrestructure A domain predicate) :
    ∃ B : ∀ sort, Set (M.Carrier sort),
      (∀ sort, B sort ⊆ A sort) ∧ Countable (Σ sort, B sort) ∧
        IsDefinablePredicateOver M.toPrestructure B domain predicate := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  let B := definable.countableParameterSupport
  refine ⟨B, ?_, definable.countable_total_countableParameterSupport, ?_⟩
  · intro sort value hvalue
    obtain ⟨name, hname⟩ :=
      definable.countableParameterSupport_subset_range sort hvalue
    rw [← hname]
    exact name.2
  · rw [← hdefinable]
    exact definable.isDefinablePredicateOver_countableParameterSupport

end IsDefinablePredicateOver

/-- Every point in `dcl(A)` is definable over a countable total subfamily of
`A`. -/
theorem exists_countable_subset_definableClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort) (hpoint : point ∈ definableClosure M A sort) :
    ∃ B : ∀ sort, Set (M.Carrier sort),
      (∀ parameterSort, B parameterSort ⊆ A parameterSort) ∧
        Countable (Σ parameterSort, B parameterSort) ∧
          point ∈ definableClosure M B sort :=
  IsDefinablePredicateOver.exists_countable_subset hpoint

/-- Every set definable over `A` is definable over a countable total
subfamily of `A`. -/
theorem IsDefinableSetOver.exists_countable_subset
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    (set : Set (M.Carrier sort)) (hset : IsDefinableSetOver M A set) :
    ∃ B : ∀ sort, Set (M.Carrier sort),
      (∀ parameterSort, B parameterSort ⊆ A parameterSort) ∧
        Countable (Σ parameterSort, B parameterSort) ∧
          IsDefinableSetOver M B set :=
  IsDefinablePredicateOver.exists_countable_subset hset

/-- Every point in `acl(A)` is algebraic over a countable total subfamily of
`A`. -/
theorem exists_countable_subset_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort) (hpoint : point ∈ algebraicClosure M A sort) :
    ∃ B : ∀ parameterSort, Set (M.Carrier parameterSort),
      (∀ parameterSort, B parameterSort ⊆ A parameterSort) ∧
        Countable (Σ parameterSort, B parameterSort) ∧
          point ∈ algebraicClosure M B sort := by
  obtain ⟨set, hcompact, hmem, hset⟩ := hpoint
  obtain ⟨B, hBA, hcountable, hsetB⟩ := hset.exists_countable_subset A set
  exact ⟨B, hBA, hcountable, set, hcompact, hmem, hsetB⟩

end
end ContinuousLogic
