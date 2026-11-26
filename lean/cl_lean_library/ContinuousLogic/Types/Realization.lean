import ContinuousLogic.Types.Topology
import ContinuousLogic.Elementary.Enlargement
import Mathlib.Topology.Ultrafilter

/-!
# Realization of complete types in elementary ultrapowers

Every point of the complete type space is a limit of profiles realized in
the source structure.  An ultrafilter witnessing this closure membership,
together with Łoś's theorem, realizes the limiting profile exactly in the
completed metric ultrapower.  The diagonal map makes that ultrapower an
elementary extension of the source.

This gives the semantic bridge from formula-value profiles to BBHU complete
rational-condition types without assuming compactness or any external
monster-model theorem.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

universe u v w x z κ q

namespace ParameterizedFormula

/-- Replace a parameterized formula by the formula measuring the distance of
its value from one fixed target truth value. -/
def distanceFrom
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L Parameters domain)
    (target : TruthValue) : ParameterizedFormula L Parameters domain where
  formulaArity := formula.formulaArity
  formulaDomain := formula.formulaDomain
  source := formula.source
  formula := .connective (Connective.distanceFrom target) (fun _ ↦ formula.formula)

@[simp]
theorem distanceFrom_value
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L Parameters domain)
    (target : TruthValue) (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (formula.distanceFrom target).value M parameter tuple =
      TruthValue.metricDistance (formula.value M parameter tuple) target := by
  simp only [distanceFrom, value, Formula.realize,
    Connective.distanceFrom_apply]
  congr

/-- Elementarity gives simultaneous approximation in the source of the
values of any finite family of parameterized formulas at one ambient tuple.
-/
theorem exists_forall_value_dist_lt_of_elementaryEmbedding
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity} {formulaCount : ℕ}
    (formulas : Fin formulaCount →
      ParameterizedFormula L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, κ} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (ambientTuple : N.Assignment domain)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ tuple : M.Assignment domain, ∀ i,
      dist ((formulas i).value M parameter tuple)
        ((formulas i).value N
          (fun sort name ↦ embedding sort (parameter sort name))
          ambientTuple) < ε := by
  let targetValue (i : Fin formulaCount) : TruthValue :=
    (formulas i).value N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple
  let conditions (i : Fin formulaCount) :
      ParameterizedFormulaCondition L Parameters domain :=
    ((formulas i).distanceFrom (targetValue i)).exact
  have hsatisfied : ∀ i, (conditions i).SatisfiedBy N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple := by
    intro i
    change ((((formulas i).distanceFrom (targetValue i)).exact).condition).SatisfiedBy
      N ((((formulas i).distanceFrom (targetValue i)).exact).assignment N
        (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple)
    change (FormulaCondition.exact
      ((formulas i).distanceFrom (targetValue i)).formula).SatisfiedBy N _
    rw [FormulaCondition.exact_satisfiedBy_iff]
    change ((formulas i).distanceFrom (targetValue i)).value N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple = trueValue
    rw [distanceFrom_value]
    apply Subtype.ext
    simp only [TruthValue.metricDistance_coe, targetValue, dist_self,
      trueValue_coe]
  let fallback : ∀ sort, M.Carrier sort :=
    fun sort ↦ Classical.choice (M.carrierNonempty sort)
  obtain ⟨tuple, htuple⟩ :=
    ParameterizedFormulaCondition.exists_forall_violation_lt_of_elementaryEmbedding
      conditions embedding parameter fallback ambientTuple hsatisfied ε hε
  refine ⟨tuple, fun i ↦ ?_⟩
  have hi := htuple i
  change (TruthValue.upperViolation rationalTrueValue
      (((formulas i).distanceFrom (targetValue i)).value M parameter tuple) : ℝ) < ε at hi
  rw [distanceFrom_value] at hi
  simpa only [TruthValue.upperViolation, TruthValue.metricDistance_coe,
    rationalTrueValue_coe, Rat.cast_zero, sub_zero,
    max_eq_left dist_nonneg, targetValue] using hi

/-- Evaluation of a parameterized formula on the canonical image of a
family of tuples in a completed metric ultrapower is the ultralimit of its
coordinate evaluations. -/
theorem value_completedReducedProduct
    {L : Signature.{u, v, w}} {ι : Type κ}
    (U : Ultrafilter ι) (M : Prestructure.{u, v, w, x} L)
    {Parameters : L.SortType → Type z}
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L Parameters domain)
    (tuples : ι → M.Assignment domain) :
    formula.value
        (ReducedProduct.completedReducedProduct U
          (fun _ : ι ↦ M)).toPrestructure
        (fun sort name ↦ ReducedProduct.diagonalCompleted U M sort
          (parameter sort name))
        ((ReducedProduct.rawPrestructure U
          (fun _ : ι ↦ M)).completionEmbedding.mapAssignment
            (fun i index ↦ tuples index i)) =
      TruthValue.ultralimit U
        (fun index ↦ formula.value M parameter (tuples index)) := by
  let rawParameter : ∀ sort, Parameters sort →
      (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).Carrier sort :=
    fun sort name ↦ ReducedProduct.diagonalRaw U M sort
      (parameter sort name)
  let rawTuple :
      (ReducedProduct.rawPrestructure U
        (fun _ : ι ↦ M)).Assignment domain :=
    fun i index ↦ tuples index i
  let rawAssignment :
      (ReducedProduct.rawPrestructure U
        (fun _ : ι ↦ M)).Assignment formula.formulaDomain :=
    formula.assignment
      (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M))
      rawParameter rawTuple
  have hcoordinate (index : ι) :
      ReducedProduct.coordinateAssignment U (fun _ : ι ↦ M)
          rawAssignment index =
        formula.assignment M parameter (tuples index) := by
    funext i
    exact (formula.source i).value_representative_apply
      U M parameter tuples index
  have hassignment :
      formula.assignment
          (ReducedProduct.completedReducedProduct U
            (fun _ : ι ↦ M)).toPrestructure
          (fun sort name ↦ ReducedProduct.diagonalCompleted U M sort
            (parameter sort name))
          ((ReducedProduct.rawPrestructure U
            (fun _ : ι ↦ M)).completionEmbedding.mapAssignment
              (fun i index ↦ tuples index i)) =
        ((ReducedProduct.rawPrestructure U
          (fun _ : ι ↦ M)).completionEmbedding.mapAssignment
            rawAssignment) := by
    funext i
    have hmap := (formula.source i).map_value
      (ReducedProduct.rawPrestructure U
        (fun _ : ι ↦ M)).completionElementaryEmbedding rawParameter rawTuple
    simpa [assignment, rawAssignment, rawParameter, rawTuple,
      ReducedProduct.completedReducedProduct,
      ReducedProduct.diagonalCompleted,
      Prestructure.completionElementaryEmbedding, Embedding.comp,
      Embedding.mapAssignment] using hmap.symm
  unfold value
  rw [hassignment,
    ReducedProduct.formula_realize_completed U (fun _ : ι ↦ M)
      formula.formula rawAssignment]
  apply congrArg (TruthValue.ultralimit U)
  funext index
  rw [hcoordinate index]

end ParameterizedFormula

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- The full profile of a tuple in any elementary extension belongs to the
complete type space over the source. -/
theorem realizedProfile_mem_completeTypeSpace
    {N : Prestructure.{u, v, w, κ} L}
    (embedding : ElementaryEmbedding M N)
    (ambientTuple : N.Assignment domain) :
    realizedCompleteTypeProfile N
        (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple ∈
      CompleteTypeSpace M parameter domain := by
  classical
  rw [CompleteTypeSpace]
  apply mem_closure_iff.2
  intro neighborhood hopen hprofile
  obtain ⟨formulas, coordinateNeighborhood, hcoordinates, hsubset⟩ :=
    isOpen_pi_iff.mp hopen
      (realizedCompleteTypeProfile N
        (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple)
      hprofile
  by_cases hformulas : formulas.Nonempty
  · have hradiusExists (formula : ParameterizedFormula L Parameters domain)
        (hformula : formula ∈ formulas) :
        ∃ radius > 0,
          Metric.ball
              (realizedCompleteTypeProfile N
                (fun sort name ↦ embedding sort (parameter sort name))
                ambientTuple formula) radius ⊆
            coordinateNeighborhood formula :=
      Metric.isOpen_iff.mp (hcoordinates formula hformula).1 _
        (hcoordinates formula hformula).2
    let radius (formula : ParameterizedFormula L Parameters domain) : ℝ :=
      if hformula : formula ∈ formulas then
        Classical.choose (hradiusExists formula hformula)
      else 1
    have hradius_pos (formula : ParameterizedFormula L Parameters domain)
        (hformula : formula ∈ formulas) : 0 < radius formula := by
      simp only [radius, dif_pos hformula]
      exact (Classical.choose_spec (hradiusExists formula hformula)).1
    have hball (formula : ParameterizedFormula L Parameters domain)
        (hformula : formula ∈ formulas) :
        Metric.ball
            (realizedCompleteTypeProfile N
              (fun sort name ↦ embedding sort (parameter sort name))
              ambientTuple formula) (radius formula) ⊆
          coordinateNeighborhood formula := by
      simp only [radius, dif_pos hformula]
      exact (Classical.choose_spec (hradiusExists formula hformula)).2
    let tolerance : ℝ := formulas.inf' hformulas radius
    have htolerance_pos : 0 < tolerance := by
      exact Finset.inf'_mem (Set.Ioi (0 : ℝ))
        (by
          intro first hfirst second hsecond
          change 0 < first at hfirst
          change 0 < second at hsecond
          change 0 < min first second
          exact lt_min hfirst hsecond)
        formulas hformulas radius hradius_pos
    let IndexedFormula :=
      { formula : ParameterizedFormula L Parameters domain //
        formula ∈ formulas }
    let enumeration : Fin (Fintype.card IndexedFormula) ≃ IndexedFormula :=
      (Fintype.equivFin IndexedFormula).symm
    let indexedFormula (i : Fin (Fintype.card IndexedFormula)) :
        ParameterizedFormula L Parameters domain :=
      (enumeration i).1
    obtain ⟨sourceTuple, hsourceTuple⟩ :=
      ParameterizedFormula.exists_forall_value_dist_lt_of_elementaryEmbedding
        indexedFormula embedding parameter ambientTuple tolerance
        htolerance_pos
    let sourceProfile :=
      realizedCompleteTypeProfile M parameter sourceTuple
    have hpi : sourceProfile ∈
        (formulas : Set (ParameterizedFormula L Parameters domain)).pi
          coordinateNeighborhood := by
      rw [Set.mem_pi]
      intro formula hformula
      let index : Fin (Fintype.card IndexedFormula) :=
        enumeration.symm ⟨formula, hformula⟩
      have hindex := hsourceTuple index
      have hindexedFormula : indexedFormula index = formula := by
        change (enumeration (enumeration.symm ⟨formula, hformula⟩)).1 = formula
        rw [Equiv.apply_symm_apply]
      have htolerance_le : tolerance ≤ radius formula :=
        Finset.inf'_le radius hformula
      apply hball formula hformula
      rw [Metric.mem_ball]
      simpa only [sourceProfile, realizedCompleteTypeProfile_apply,
        hindexedFormula] using hindex.trans_le htolerance_le
    exact ⟨sourceProfile, hsubset hpi, ⟨sourceTuple, rfl⟩⟩
  · have hformulas_empty : formulas = ∅ := Finset.not_nonempty_iff_eq_empty.mp hformulas
    let sourceTuple : M.Assignment domain :=
      fun i ↦ Classical.choice (M.carrierNonempty (domain i))
    let sourceProfile := realizedCompleteTypeProfile M parameter sourceTuple
    have hpi : sourceProfile ∈
        (formulas : Set (ParameterizedFormula L Parameters domain)).pi
          coordinateNeighborhood := by
      rw [Set.mem_pi]
      intro formula hformula
      simp only [hformulas_empty, Finset.coe_empty, Set.mem_empty_iff_false]
        at hformula
    exact ⟨sourceProfile, hsubset hpi, ⟨sourceTuple, rfl⟩⟩

/-- The complete type-space point represented by a tuple in an elementary
extension. -/
def typeOfElementaryExtension
    {N : Prestructure.{u, v, w, κ} L}
    (embedding : ElementaryEmbedding M N)
    (ambientTuple : N.Assignment domain) :
    CompleteTypeSpace M parameter domain :=
  ⟨realizedCompleteTypeProfile N
      (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple,
    realizedProfile_mem_completeTypeSpace embedding ambientTuple⟩

@[simp]
theorem typeOfElementaryExtension_apply
    {N : Prestructure.{u, v, w, κ} L}
    (embedding : ElementaryEmbedding M N)
    (ambientTuple : N.Assignment domain)
    (formula : ParameterizedFormula L Parameters domain) :
    (typeOfElementaryExtension (parameter := parameter)
      embedding ambientTuple).1 formula =
      formula.value N
        (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple :=
  rfl

/-- Mapping a realization through a further elementary embedding does not
change the complete type it represents over the original base. -/
theorem typeOfElementaryExtension_comp_mapAssignment
    {N : Prestructure.{u, v, w, κ} L}
    {P : Prestructure.{u, v, w, q} L}
    (first : ElementaryEmbedding M N)
    (second : ElementaryEmbedding N P)
    (tuple : N.Assignment domain) :
    typeOfElementaryExtension (parameter := parameter)
        (second.comp first) (second.toEmbedding.mapAssignment tuple) =
      typeOfElementaryExtension (parameter := parameter) first tuple := by
  apply Subtype.ext
  funext formula
  have hassignment :
      formula.assignment P
          (fun sort name ↦ (second.comp first) sort (parameter sort name))
          (second.toEmbedding.mapAssignment tuple) =
        second.toEmbedding.mapAssignment
          (formula.assignment N
            (fun sort name ↦ first sort (parameter sort name)) tuple) := by
    funext i
    exact ((formula.source i).map_value second
      (fun sort name ↦ first sort (parameter sort name)) tuple).symm
  unfold typeOfElementaryExtension
  simp only [realizedCompleteTypeProfile_apply, ParameterizedFormula.value]
  rw [hassignment]
  exact (second.map_formula formula.formula _).symm

/-- In the rational-condition presentation, an elementary-extension point is
exactly the ordinary complete type of its ambient tuple. -/
theorem conditionType_typeOfElementaryExtension
    {N : Prestructure.{u, v, w, κ} L}
    (embedding : ElementaryEmbedding M N)
    (ambientTuple : N.Assignment domain) :
    CompleteTypeProfile.conditionType
        (typeOfElementaryExtension (parameter := parameter)
          embedding ambientTuple).1 =
      TuplePartialType.completeType N
        (fun sort name ↦ embedding sort (parameter sort name)) ambientTuple :=
  CompleteTypeProfile.conditionType_realizedCompleteTypeProfile _ _ _

/-- An ultrafilter on the ambient profile space which is supported on
profiles realized in `M` and converges to the given complete type. -/
def realizingUltrafilter
    (type : CompleteTypeSpace M parameter domain) :
    Ultrafilter (CompleteTypeProfile L Parameters domain) :=
  Classical.choose (mem_closure_iff_ultrafilter.mp type.2)

/-- The realizing ultrafilter is supported on profiles realized in the
source structure. -/
theorem range_mem_realizingUltrafilter
    (type : CompleteTypeSpace M parameter domain) :
    Set.range (realizedCompleteTypeProfile M parameter :
      M.Assignment domain → CompleteTypeProfile L Parameters domain) ∈
        realizingUltrafilter type :=
  (Classical.choose_spec (mem_closure_iff_ultrafilter.mp type.2)).1

/-- The realizing ultrafilter converges to the chosen complete profile. -/
theorem realizingUltrafilter_le_nhds
    (type : CompleteTypeSpace M parameter domain) :
    (realizingUltrafilter type :
      Filter (CompleteTypeProfile L Parameters domain)) ≤ 𝓝 type.1 :=
  (Classical.choose_spec (mem_closure_iff_ultrafilter.mp type.2)).2

/-- Choose a source tuple realizing an ambient profile whenever that profile
is realized; use an arbitrary tuple off the supporting set. -/
def tupleForRealizedProfile
    (profile : CompleteTypeProfile L Parameters domain) :
    M.Assignment domain := by
  classical
  exact if hprofile : profile ∈ Set.range
      (realizedCompleteTypeProfile M parameter :
        M.Assignment domain → CompleteTypeProfile L Parameters domain) then
    Classical.choose hprofile
  else
    fun i ↦ Classical.choice (M.carrierNonempty (domain i))

/-- Along the realizing ultrafilter, the chosen source tuple realizes its
index profile exactly. -/
theorem realizedProfile_approximatingTuple_eventuallyEq
    (type : CompleteTypeSpace M parameter domain) :
    (fun profile : CompleteTypeProfile L Parameters domain ↦
      realizedCompleteTypeProfile M parameter
      (tupleForRealizedProfile (M := M) (parameter := parameter) profile))
        =ᶠ[realizingUltrafilter type]
        (fun profile : CompleteTypeProfile L Parameters domain ↦ profile) := by
  filter_upwards [range_mem_realizingUltrafilter type] with profile hprofile
  simp only [tupleForRealizedProfile, dif_pos hprofile]
  exact Classical.choose_spec hprofile

/-- The profiles of the chosen source tuples converge pointwise to the given
complete type. -/
theorem tendsto_realizedProfile_approximatingTuple
    (type : CompleteTypeSpace M parameter domain) :
    Tendsto
      (fun profile : CompleteTypeProfile L Parameters domain ↦
        realizedCompleteTypeProfile M parameter
        (tupleForRealizedProfile (M := M) (parameter := parameter) profile))
      (realizingUltrafilter type) (𝓝 type.1) := by
  apply Tendsto.congr'
    (realizedProfile_approximatingTuple_eventuallyEq type).symm
  simpa only [tendsto_id] using realizingUltrafilter_le_nhds type

/-- The tuple in the completed metric ultrapower represented by the source
tuples chosen along the realizing ultrafilter. -/
def ultrapowerTuple (type : CompleteTypeSpace M parameter domain) :
    (ReducedProduct.completedReducedProduct
      (realizingUltrafilter type) (fun _ ↦ M)).toPrestructure.Assignment
        domain :=
  (ReducedProduct.rawPrestructure
    (realizingUltrafilter type) (fun _ ↦ M)).completionEmbedding.mapAssignment
      (fun i profile ↦
        tupleForRealizedProfile (M := M) (parameter := parameter) profile i)

/-- Interpret source parameters in the completed ultrapower by the diagonal
elementary embedding. -/
def ultrapowerParameter (type : CompleteTypeSpace M parameter domain) :
    ∀ sort, Parameters sort →
      (ReducedProduct.completedReducedProduct
        (realizingUltrafilter type) (fun _ ↦ M)).Carrier sort :=
  fun sort name ↦ ReducedProduct.diagonalCompleted
    (realizingUltrafilter type) M sort (parameter sort name)

/-- The diagonal map exhibits the realizing ultrapower as an elementary
extension of the source. -/
def ultrapowerElementaryEmbedding
    (type : CompleteTypeSpace M parameter domain) :
    ElementaryEmbedding M
      (ReducedProduct.completedReducedProduct
        (realizingUltrafilter type) (fun _ ↦ M)).toPrestructure :=
  ReducedProduct.diagonalCompletedElementaryEmbedding
    (realizingUltrafilter type) M

/-- Every complete type-space point is realized exactly in the completed
metric ultrapower selected by its closure witness. -/
theorem realizedCompleteTypeProfile_ultrapowerTuple
    (type : CompleteTypeSpace M parameter domain) :
    realizedCompleteTypeProfile
        (ReducedProduct.completedReducedProduct
          (realizingUltrafilter type) (fun _ ↦ M)).toPrestructure
        (ultrapowerParameter type) (ultrapowerTuple type) =
      type.1 := by
  funext formula
  rw [realizedCompleteTypeProfile_apply]
  change formula.value
      (ReducedProduct.completedReducedProduct
        (realizingUltrafilter type) (fun _ ↦ M)).toPrestructure
      (fun sort name ↦ ReducedProduct.diagonalCompleted
        (realizingUltrafilter type) M sort (parameter sort name))
      ((ReducedProduct.rawPrestructure
        (realizingUltrafilter type) (fun _ ↦ M)).completionEmbedding.mapAssignment
          (fun i profile ↦
            tupleForRealizedProfile (M := M) (parameter := parameter) profile i)) =
    type.1 formula
  rw [
    formula.value_completedReducedProduct
      (realizingUltrafilter type) M parameter
      (fun profile ↦
        tupleForRealizedProfile (M := M) (parameter := parameter) profile)]
  apply Ultralimit.eq_of_tendsto
  exact (continuous_apply formula).continuousAt.tendsto.comp
    (tendsto_realizedProfile_approximatingTuple type)

/-- In the BBHU rational-condition presentation, the same ultrapower tuple
realizes exactly the condition type determined by the type-space point. -/
theorem completeType_ultrapowerTuple
    (type : CompleteTypeSpace M parameter domain) :
    TuplePartialType.completeType
        (ReducedProduct.completedReducedProduct
          (realizingUltrafilter type) (fun _ ↦ M)).toPrestructure
        (ultrapowerParameter type) (ultrapowerTuple type) =
      CompleteTypeProfile.conditionType type.1 := by
  rw [← CompleteTypeProfile.conditionType_realizedCompleteTypeProfile,
    realizedCompleteTypeProfile_ultrapowerTuple]

end CompleteTypeSpace

end

end ContinuousLogic
