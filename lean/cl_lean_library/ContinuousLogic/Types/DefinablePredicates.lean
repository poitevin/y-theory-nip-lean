import ContinuousLogic.Types.Definable

/-!
# Definable predicates and quantifier closure

This module implements the structure-level uniform-closure definition from
BBHU Definition 9.1.  Its syntactic core binds the head object variable of a
parameterized formula while retaining exactly the surviving object and
parameter sources; no dummy names or sortwise inhabitance assumptions are
introduced.  Exact evaluation then proves that structure definable predicates
are closed under controlled finitary connectives and both primitive
quantifiers.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x z

private theorem quantifier_subst_symm_subst {A : Sort u} {first second : A}
    (motive : A → Sort v) (h : first = second) (value : motive second) :
    h ▸ (h.symm ▸ value) = value := by
  cases h
  rfl

private theorem quantifier_dependent_map_subst {A : Sort u}
    {first second : A} {First : A → Sort v} {Second : A → Sort w}
    (map : ∀ a, First a → Second a) (h : first = second)
    (value : First second) :
    map first (h.symm ▸ value) = h.symm ▸ map second value := by
  cases h
  rfl

private theorem realize_castSort {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity} {first second : L.SortType}
    (h : first = second) (term : Term L domain first)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    (h ▸ term).realize M assignment = h ▸ term.realize M assignment := by
  cases h
  rfl

namespace TupleVariableSource

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {bound sort : L.SortType}

/-- Remove the newly bound head object variable from a source.  The head
source itself has no image; old object variables and parameters survive. -/
def dropHead :
    TupleVariableSource (Context.cons bound domain) Parameters sort →
      Option (TupleVariableSource domain Parameters sort)
  | .parameter name => some (.parameter name)
  | .variable var =>
      match var with
      | .ofIndex index =>
          Fin.cases none (fun i ↦ some (.variable
            (Context.Variable.ofIndex (L := L) (Γ := domain) i))) index

theorem sort_eq_of_dropHead_eq_none
    (source : TupleVariableSource (Context.cons bound domain) Parameters sort)
    (hsource : source.dropHead = none) : sort = bound := by
  cases source with
  | parameter name => simp [dropHead] at hsource
  | «variable» var =>
      cases var with
      | ofIndex index =>
          cases index using Fin.cases with
          | zero => rfl
          | succ index => simp [dropHead] at hsource

theorem value_get_dropHead
    (source : TupleVariableSource (Context.cons bound domain) Parameters sort)
    (hsource : source.dropHead.isSome)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (boundValue : M.Carrier bound) (tuple : M.Assignment domain) :
    (source.dropHead.get hsource).value M parameter tuple =
      source.value M parameter (Fin.cons boundValue tuple) := by
  cases source with
  | parameter name => rfl
  | «variable» var =>
      cases var with
      | ofIndex index =>
          cases index using Fin.cases with
          | zero => simp [dropHead] at hsource
          | succ index => rfl

theorem cast_boundValue_eq_value_of_dropHead_eq_none
    (source : TupleVariableSource (Context.cons bound domain) Parameters sort)
    (hsource : source.dropHead = none)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (boundValue : M.Carrier bound) (tuple : M.Assignment domain) :
    (sort_eq_of_dropHead_eq_none source hsource).symm ▸ boundValue =
      source.value M parameter (Fin.cons boundValue tuple) := by
  cases source with
  | parameter name => simp [dropHead] at hsource
  | «variable» var =>
      cases var with
      | ofIndex index =>
          cases index using Fin.cases with
          | zero => rfl
          | succ index => simp [dropHead] at hsource

end TupleVariableSource

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity} {bound : L.SortType}

/-- An internal formula-variable occurrence not supplied by the object
variable about to be bound. -/
abbrev FreeOccurrence
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :=
  { i : Fin formula.formulaArity // (formula.source i).dropHead.isSome }

def freeOccurrenceEquiv
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :
    FreeOccurrence formula ≃ Fin (Fintype.card (FreeOccurrence formula)) :=
  Fintype.equivFin _

def quantifiedDomain
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :
    Context L (Fintype.card (FreeOccurrence formula)) :=
  fun index ↦
    formula.formulaDomain ((freeOccurrenceEquiv formula).symm index).1

theorem quantifiedDomain_equiv_apply
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (occurrence : FreeOccurrence formula) :
    quantifiedDomain formula ((freeOccurrenceEquiv formula) occurrence) =
      formula.formulaDomain occurrence.1 := by
  change formula.formulaDomain
      (((freeOccurrenceEquiv formula).symm
        ((freeOccurrenceEquiv formula) occurrence)).1) = _
  rw [(freeOccurrenceEquiv formula).symm_apply_apply occurrence]

def freeOccurrenceVariable
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (i : Fin formula.formulaArity)
    (hi : (formula.source i).dropHead.isSome) :
    Context.Variable (quantifiedDomain formula) (formula.formulaDomain i) := by
  let occurrence : FreeOccurrence formula := ⟨i, hi⟩
  let index := freeOccurrenceEquiv formula occurrence
  have hsort := quantifiedDomain_equiv_apply formula occurrence
  exact hsort ▸ Context.Variable.ofIndex index

/-- The old object-variable or parameter source belonging to a free
occurrence. -/
def freeOccurrenceSource
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (occurrence : FreeOccurrence formula) :
    TupleVariableSource domain Parameters
      (formula.formulaDomain occurrence.1) :=
  (formula.source occurrence.1).dropHead.get occurrence.2

/-- Transport a free source to its enumerated quantified-context index. -/
def quantifiedOccurrenceSource
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (occurrence : FreeOccurrence formula) :
    TupleVariableSource domain Parameters
      (quantifiedDomain formula ((freeOccurrenceEquiv formula) occurrence)) :=
  (quantifiedDomain_equiv_apply formula occurrence).symm ▸
    freeOccurrenceSource formula occurrence

/-- The source assignment of the formula after binding its head object
variable. -/
def quantifiedSource
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :
    Assignment (fun sort ↦ TupleVariableSource domain Parameters sort)
      (quantifiedDomain formula) :=
  Equiv.piCongrLeft
    (fun index ↦ TupleVariableSource domain Parameters
      (quantifiedDomain formula index))
    (freeOccurrenceEquiv formula)
    (quantifiedOccurrenceSource formula)

theorem lookup_freeOccurrenceVariable_quantifiedAssignment
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (boundValue : M.Carrier bound) (tuple : M.Assignment domain)
    (i : Fin formula.formulaArity)
    (hi : (formula.source i).dropHead.isSome) :
    Context.Variable.lookup
        (fun index ↦ (quantifiedSource formula index).value M parameter tuple)
        (freeOccurrenceVariable formula i hi) =
      (formula.source i).value M parameter (Fin.cons boundValue tuple) := by
  let occurrence : FreeOccurrence formula := ⟨i, hi⟩
  let index := freeOccurrenceEquiv formula occurrence
  have hsort := quantifiedDomain_equiv_apply formula occurrence
  have hvar : freeOccurrenceVariable formula i hi =
      hsort ▸ Context.Variable.ofIndex
        (L := L) (Γ := quantifiedDomain formula) index := by
    unfold freeOccurrenceVariable
    rfl
  rw [hvar, Context.Variable.lookup_castSort]
  change hsort ▸ (quantifiedSource formula index).value M parameter tuple = _
  have hsource : quantifiedSource formula index =
      quantifiedOccurrenceSource formula occurrence := by
    exact Equiv.piCongrLeft_apply_apply
      (fun index ↦ TupleVariableSource domain Parameters
        (quantifiedDomain formula index))
      (freeOccurrenceEquiv formula)
      (quantifiedOccurrenceSource formula) occurrence
  rw [hsource]
  unfold quantifiedOccurrenceSource freeOccurrenceSource
  generalize_proofs hsome hcast
  rw [show hsome = hi from Subsingleton.elim _ _]
  rw [show hcast = hsort.symm from Subsingleton.elim _ _]
  rw [quantifier_dependent_map_subst
    (map := fun sort source ↦ source.value M parameter tuple)
    (h := hsort)
    (value := (formula.source occurrence.1).dropHead.get occurrence.2)]
  rw [quantifier_subst_symm_subst]
  exact TupleVariableSource.value_get_dropHead
    (formula.source i) hi M parameter boundValue tuple

/-- Substitute the bound source by the new head variable and every surviving
source occurrence by its enumerated free variable. -/
def quantifyHeadSubstitution
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :
    Term.Substitution formula.formulaDomain
      (Context.cons bound (quantifiedDomain formula)) :=
  fun {sort} var ↦ by
    cases var with
    | ofIndex i =>
        by_cases hi : (formula.source i).dropHead.isSome
        · exact .variable ((freeOccurrenceVariable formula i hi).weaken bound)
        · have hnone : (formula.source i).dropHead = none := by
            exact Option.not_isSome_iff_eq_none.mp hi
          have hsort : formula.formulaDomain i = bound :=
            TupleVariableSource.sort_eq_of_dropHead_eq_none
              (formula.source i) hnone
          exact hsort.symm ▸
            Term.variable (Context.Variable.ofIndex
              (L := L) (Γ := Context.cons bound (quantifiedDomain formula)) 0)

theorem realize_substitute_quantifyHeadSubstitution
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (boundValue : M.Carrier bound) (tuple : M.Assignment domain) :
    (formula.formula.substitute (quantifyHeadSubstitution formula)).realize M
        (Fin.cons boundValue
          (fun index ↦ (quantifiedSource formula index).value M parameter tuple)) =
      formula.value M parameter (Fin.cons boundValue tuple) := by
  rw [Formula.realize_substitute]
  unfold value assignment
  apply congrArg (formula.formula.realize M)
  funext i
  change ((quantifyHeadSubstitution formula
      (Context.Variable.ofIndex i)).realize M
        (Fin.cons boundValue
          (fun index ↦
            (quantifiedSource formula index).value M parameter tuple))) = _
  simp only [quantifyHeadSubstitution]
  split
  next hi =>
    simp only [Term.realize_variable, Context.Variable.lookup_weaken_cons]
    exact lookup_freeOccurrenceVariable_quantifiedAssignment
      formula M parameter boundValue tuple i hi
  next hi =>
    have hnone := Option.not_isSome_iff_eq_none.mp hi
    have hvalue :=
      TupleVariableSource.cast_boundValue_eq_value_of_dropHead_eq_none
        (formula.source i) hnone M parameter boundValue tuple
    generalize_proofs hne hcast
    rw [realize_castSort]
    change hcast ▸ boundValue = _
    rw [show hcast =
        (TupleVariableSource.sort_eq_of_dropHead_eq_none
          (formula.source i) hnone).symm from Subsingleton.elim _ _]
    exact hvalue

/-- Bind the head object variable of a parameterized formula by an infimum,
discarding exactly the internal occurrences supplied by that variable. -/
def iInfHead
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :
    ParameterizedFormula L Parameters domain where
  formulaArity := Fintype.card (FreeOccurrence formula)
  formulaDomain := quantifiedDomain formula
  source := quantifiedSource formula
  formula := .iInf bound
    (formula.formula.substitute (quantifyHeadSubstitution formula))

/-- Bind the head object variable of a parameterized formula by a supremum. -/
def iSupHead
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain)) :
    ParameterizedFormula L Parameters domain where
  formulaArity := Fintype.card (FreeOccurrence formula)
  formulaDomain := quantifiedDomain formula
  source := quantifiedSource formula
  formula := .iSup bound
    (formula.formula.substitute (quantifyHeadSubstitution formula))

@[simp]
theorem value_iInfHead
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    formula.iInfHead.value M parameter tuple =
      ⨅ value : M.Carrier bound,
        formula.value M parameter (Fin.cons value tuple) := by
  unfold iInfHead value assignment
  simp only [Formula.realize]
  apply iInf_congr
  intro value
  exact realize_substitute_quantifyHeadSubstitution
    formula M parameter value tuple

@[simp]
theorem value_iSupHead
    (formula : ParameterizedFormula L Parameters (Context.cons bound domain))
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    formula.iSupHead.value M parameter tuple =
      ⨆ value : M.Carrier bound,
        formula.value M parameter (Fin.cons value tuple) := by
  unfold iSupHead value assignment
  simp only [Formula.realize]
  apply iSup_congr
  intro value
  exact realize_substitute_quantifyHeadSubstitution
    formula M parameter value tuple

end ParameterizedFormula

/-- A predicate on tuples in one structure that lies in the uniform closure
of parameterized formula interpretations.  This is BBHU Definition 9.1. -/
structure StructureDefinablePredicate
    (L : Signature.{u, v, w}) (Parameters : L.SortType → Type z)
    {arity : ℕ} (domain : Context L arity)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) where
  toFun : M.Assignment domain → TruthValue
  exists_formula_uniformly_close : ∀ {ε : ℝ}, 0 < ε →
    ∃ formula : ParameterizedFormula L Parameters domain, ∀ tuple,
      dist (formula.value M parameter tuple) (toFun tuple) < ε

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

instance : CoeFun (StructureDefinablePredicate L Parameters domain M parameter)
    (fun _ ↦ M.Assignment domain → TruthValue) :=
  ⟨toFun⟩

/-- Every parameterized formula interpretation is uniformly continuous in
its object tuple. -/
theorem uniformContinuous_formulaValue
    (formula : ParameterizedFormula L Parameters domain) :
    UniformContinuous (formula.value M parameter) := by
  apply DistanceControl.Controls.uniformContinuous
    (ω := formula.formula.modulus)
  intro first second
  simpa only [tupleNNDist, nndist_pi_def] using
    formula.nndist_value_le M parameter first second

/-- A uniform limit of formula interpretations is itself uniformly
continuous, so the closure package really does define a metric predicate. -/
theorem uniformContinuous
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    UniformContinuous predicate := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨formula, hformula⟩ :=
    predicate.exists_formula_uniformly_close hthird
  obtain ⟨δ, hδ, hcontinuous⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_formulaValue (M := M) (parameter := parameter) formula)
      (ε / 3) hthird
  refine ⟨δ, hδ, fun {first second} hdist ↦ ?_⟩
  have hfirst := hformula first
  have hsecond := hformula second
  have hmiddle := hcontinuous hdist
  calc
    dist (predicate first) (predicate second) ≤
        dist (predicate first) (formula.value M parameter first) +
          dist (formula.value M parameter first) (predicate second) :=
      dist_triangle _ _ _
    _ ≤ dist (predicate first) (formula.value M parameter first) +
        (dist (formula.value M parameter first)
            (formula.value M parameter second) +
          dist (formula.value M parameter second) (predicate second)) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by
      gcongr
      simpa only [dist_comm] using hfirst
    _ = ε := by ring

@[ext]
theorem ext
    {first second : StructureDefinablePredicate L Parameters domain M parameter}
    (h : first.toFun = second.toFun) : first = second := by
  cases first
  cases second
  cases h
  rfl

/-- Every parameterized formula defines a structure predicate. -/
def ofFormula (formula : ParameterizedFormula L Parameters domain) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := formula.value M parameter
  exists_formula_uniformly_close := by
    intro ε hε
    exact ⟨formula, fun tuple ↦ by simpa using hε⟩

/-- Structure definable predicates are closed under every controlled finitary
semantic connective. -/
noncomputable def applyConnective {count : ℕ} (gate : Connective count)
    (predicates : Fin count →
      StructureDefinablePredicate L Parameters domain M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦ gate (fun i ↦ predicates i tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨δ, hδ, hgate⟩ := gate.exists_coordinatewise_tolerance hε
    have hexists : ∀ i : Fin count,
        ∃ formula : ParameterizedFormula L Parameters domain, ∀ tuple,
          dist (formula.value M parameter tuple) (predicates i tuple) < δ :=
      fun i ↦ (predicates i).exists_formula_uniformly_close hδ
    choose formulas hformulas using hexists
    refine ⟨ParameterizedFormula.applyConnective gate formulas, fun tuple ↦ ?_⟩
    rw [ParameterizedFormula.value_applyConnective]
    change |(gate (fun i ↦ (formulas i).value M parameter tuple) : ℝ) -
      (gate (fun i ↦ predicates i tuple) : ℝ)| < ε
    apply hgate
    intro i
    simpa only [Real.dist_eq] using hformulas i tuple

/-- Scale a definable predicate by a fixed truth value. -/
noncomputable def mulLeft (weight : TruthValue)
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter :=
  applyConnective (Connective.mulLeft weight) (fun _ ↦ predicate)

@[simp]
theorem mulLeft_apply (weight : TruthValue)
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    mulLeft weight predicate tuple = TruthValue.product weight (predicate tuple) :=
  rfl

/-- The finite maximum of a family of definable predicates. -/
noncomputable def finiteSup {count : ℕ}
    (predicates : Fin count →
      StructureDefinablePredicate L Parameters domain M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter :=
  applyConnective (Connective.finiteSup count) predicates

@[simp]
theorem finiteSup_apply {count : ℕ}
    (predicates : Fin count →
      StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    finiteSup predicates tuple = Finset.univ.sup (fun i ↦ predicates i tuple) :=
  rfl

/-- The finite minimum of a family of definable predicates. -/
noncomputable def finiteInf {count : ℕ}
    (predicates : Fin count →
      StructureDefinablePredicate L Parameters domain M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter :=
  applyConnective (Connective.finiteInf count) predicates

@[simp]
theorem finiteInf_apply {count : ℕ}
    (predicates : Fin count →
      StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    finiteInf predicates tuple = Finset.univ.inf (fun i ↦ predicates i tuple) :=
  rfl

/-- Quantify a structure definable predicate by an infimum over a new head
object variable. -/
noncomputable def iInf {bound : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦
    ⨅ value : M.Carrier bound, predicate (Fin.cons value tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      predicate.exists_formula_uniformly_close (half_pos hε)
    refine ⟨formula.iInfHead, fun tuple ↦ ?_⟩
    rw [ParameterizedFormula.value_iInfHead]
    change |((↑(⨅ value : M.Carrier bound,
        formula.value M parameter (Fin.cons value tuple)) : ℝ) -
      (↑(⨅ value : M.Carrier bound,
        predicate (Fin.cons value tuple)) : ℝ))| < ε
    refine (abs_coe_iInf_sub_coe_iInf_le (first := fun value ↦
      formula.value M parameter (Fin.cons value tuple))
      (second := fun value ↦ predicate (Fin.cons value tuple))
      ?_).trans_lt (half_lt_self hε)
    intro value
    simpa only [Real.dist_eq] using (hformula (Fin.cons value tuple)).le

/-- Quantify a structure definable predicate by a supremum over a new head
object variable. -/
noncomputable def iSup {bound : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦
    ⨆ value : M.Carrier bound, predicate (Fin.cons value tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      predicate.exists_formula_uniformly_close (half_pos hε)
    refine ⟨formula.iSupHead, fun tuple ↦ ?_⟩
    rw [ParameterizedFormula.value_iSupHead]
    change |((↑(⨆ value : M.Carrier bound,
        formula.value M parameter (Fin.cons value tuple)) : ℝ) -
      (↑(⨆ value : M.Carrier bound,
        predicate (Fin.cons value tuple)) : ℝ))| < ε
    refine (abs_coe_iSup_sub_coe_iSup_le (first := fun value ↦
      formula.value M parameter (Fin.cons value tuple))
      (second := fun value ↦ predicate (Fin.cons value tuple))
      ?_).trans_lt (half_lt_self hε)
    intro value
    simpa only [Real.dist_eq] using (hformula (Fin.cons value tuple)).le

end StructureDefinablePredicate

end
end ContinuousLogic
