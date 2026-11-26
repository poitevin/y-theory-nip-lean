import ContinuousLogic.Types.Metric

/-!
# Type spaces over an arbitrary theory

For a theory `T` that need not be complete, BBHU's `S_n(T)` consists of the
parameter-free complete profiles realized in models of `T`.  We use the same
all-formula profile coordinates as `CompleteTypeSpace`: in a fixed carrier
universe, `TheoryTypeSpace` is the pointwise closure of profiles of tuples in
all models of `T`.

The closure presentation gives the logic topology directly and makes the
space compact Hausdorff.  Variable restriction is inherited from the generic
profile reindexing API.  Its surjectivity is proved under the exact condition
that assignments extend along the renaming in every model of the theory; the
canonical projection from a prepended context to its suffix satisfies this
condition because every structure sort is nonempty.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

universe u v w x κ

/-- The empty sort-indexed family of parameter names used for types over no
named parameters. -/
abbrev ParameterFreeNames (L : Signature.{u, v, w}) (_ : L.SortType) : Type :=
  PEmpty

/-- The unique interpretation of the empty parameter-name family. -/
def parameterFreeInterpretation
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L) :
    ∀ sort, ParameterFreeNames L sort → M.Carrier sort :=
  fun _ name ↦ nomatch name

namespace Theory

/-- A completed metric reduced product of models of a theory is again a
model of that theory. -/
theorem models_completedReducedProduct
    {L : Signature.{u, v, w}} {theory : Theory L} {ι : Type κ}
    (U : Ultrafilter ι) (models : ι → Prestructure.{u, v, w, x} L)
    (hmodels : ∀ i, Theory.Models theory (models i)) :
    Theory.Models theory
      (ReducedProduct.completedReducedProduct U models).toPrestructure := by
  intro condition hcondition
  cases condition with
  | upper sentence threshold =>
      change (Formula.sentenceValue sentence
          (ReducedProduct.completedReducedProduct U models).toPrestructure : ℝ) ≤
        ((threshold : ℚ) : ℝ)
      rw [ReducedProduct.sentenceValue_completed]
      apply TruthValue.ultralimit_coe_le_of_eventually_le
      filter_upwards [] with index
      exact hmodels index _ hcondition
  | lower sentence threshold =>
      change ((threshold : ℚ) : ℝ) ≤
        (Formula.sentenceValue sentence
          (ReducedProduct.completedReducedProduct U models).toPrestructure : ℝ)
      rw [ReducedProduct.sentenceValue_completed]
      apply TruthValue.le_ultralimit_coe_of_eventually_le
      filter_upwards [] with index
      exact hmodels index _ hcondition

end Theory

namespace ParameterizedFormula

/-- Parameter-free formula evaluation in a varying-model completed reduced
product is the ultralimit of the coordinate evaluations. -/
theorem value_completedReducedProduct_parameterFree
    {L : Signature.{u, v, w}} {ι : Type κ}
    (U : Ultrafilter ι) (models : ι → Prestructure.{u, v, w, x} L)
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L (ParameterFreeNames L) domain)
    (tuples : ∀ index, (models index).Assignment domain) :
    formula.value
        (ReducedProduct.completedReducedProduct U models).toPrestructure
        (parameterFreeInterpretation
          (ReducedProduct.completedReducedProduct U models).toPrestructure)
        ((ReducedProduct.rawPrestructure U models).completionEmbedding.mapAssignment
          (fun i index ↦ tuples index i)) =
      TruthValue.ultralimit U
        (fun index ↦ formula.value (models index)
          (parameterFreeInterpretation (models index)) (tuples index)) := by
  let rawParameter : ∀ sort, ParameterFreeNames L sort →
      (ReducedProduct.rawPrestructure U models).Carrier sort :=
    parameterFreeInterpretation (ReducedProduct.rawPrestructure U models)
  let rawTuple :
      (ReducedProduct.rawPrestructure U models).Assignment domain :=
    fun i index ↦ tuples index i
  let rawAssignment :
      (ReducedProduct.rawPrestructure U models).Assignment
        formula.formulaDomain :=
    formula.assignment (ReducedProduct.rawPrestructure U models)
      rawParameter rawTuple
  have hsourceValue {sort : L.SortType}
      (source : TupleVariableSource domain (ParameterFreeNames L) sort)
      (index : ι) :
      source.value (ReducedProduct.rawPrestructure U models)
          rawParameter rawTuple index =
        source.value (models index)
          (parameterFreeInterpretation (models index)) (tuples index) := by
    cases source with
    | «variable» var => cases var; rfl
    | parameter name => exact nomatch name
  have hcoordinate (index : ι) :
      ReducedProduct.coordinateAssignment U models rawAssignment index =
        formula.assignment (models index)
          (parameterFreeInterpretation (models index)) (tuples index) := by
    funext i
    exact hsourceValue (formula.source i) index
  have hparameter :
      parameterFreeInterpretation
          (ReducedProduct.completedReducedProduct U models).toPrestructure =
        (fun sort name ↦
          (ReducedProduct.rawPrestructure U models).completionEmbedding sort
            (rawParameter sort name)) := by
    funext sort name
    exact nomatch name
  have hassignment :
      formula.assignment
          (ReducedProduct.completedReducedProduct U models).toPrestructure
          (parameterFreeInterpretation
            (ReducedProduct.completedReducedProduct U models).toPrestructure)
          ((ReducedProduct.rawPrestructure U models).completionEmbedding.mapAssignment
            rawTuple) =
        (ReducedProduct.rawPrestructure U models).completionEmbedding.mapAssignment
          rawAssignment := by
    rw [hparameter]
    funext i
    have hmap := (formula.source i).map_value
      (ReducedProduct.rawPrestructure U models).completionElementaryEmbedding
      rawParameter rawTuple
    simpa [assignment, rawAssignment, rawParameter, rawTuple,
      parameterFreeInterpretation, ReducedProduct.completedReducedProduct,
      Prestructure.completionElementaryEmbedding, Embedding.mapAssignment]
      using hmap.symm
  unfold value
  rw [hassignment,
    ReducedProduct.formula_realize_completed U models
      formula.formula rawAssignment]
  apply congrArg (TruthValue.ultralimit U)
  funext index
  rw [hcoordinate index]

end ParameterizedFormula

/-- A tuple in one model of a possibly incomplete theory. -/
structure TheoryRealization
    {L : Signature.{u, v, w}} (theory : Theory L)
    {arity : ℕ} (domain : Context L arity) where
  model : Prestructure.{u, v, w, x} L
  models : Theory.Models theory model
  tuple : model.Assignment domain

namespace TheoryRealization

variable {L : Signature.{u, v, w}} {theory : Theory L}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}

/-- The parameter-free complete profile of a theory realization. -/
def profile (realization : TheoryRealization.{u, v, w, x} theory domain) :
    CompleteTypeProfile L (ParameterFreeNames L) domain :=
  realizedCompleteTypeProfile realization.model
    (parameterFreeInterpretation realization.model) realization.tuple

@[simp]
theorem profile_apply
    (realization : TheoryRealization.{u, v, w, x} theory domain)
    (formula : ParameterizedFormula L (ParameterFreeNames L) domain) :
    realization.profile formula =
      formula.value realization.model
        (parameterFreeInterpretation realization.model) realization.tuple :=
  rfl

/-- Pull a theory realization back along a typed variable renaming. -/
def pullVariables (map : Context.Renaming domain otherDomain)
    (realization : TheoryRealization.{u, v, w, x} theory otherDomain) :
    TheoryRealization.{u, v, w, x} theory domain where
  model := realization.model
  models := realization.models
  tuple := map.pullAssignment realization.tuple

@[simp]
theorem profile_pullVariables
    (map : Context.Renaming domain otherDomain)
    (realization : TheoryRealization.{u, v, w, x} theory otherDomain) :
    (realization.pullVariables map).profile =
      CompleteTypeProfile.restrictVariables map realization.profile := by
  exact (CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile
    map realization.model (parameterFreeInterpretation realization.model)
      realization.tuple).symm

end TheoryRealization

/-- The parameter-free complete type space of a possibly incomplete theory,
formed in one fixed carrier universe. -/
def TheoryTypeSpace
    {L : Signature.{u, v, w}} (theory : Theory L)
    {arity : ℕ} (domain : Context L arity) :=
  closure (Set.range
    (TheoryRealization.profile :
      TheoryRealization.{u, v, w, x} theory domain →
        CompleteTypeProfile L (ParameterFreeNames L) domain))

namespace TheoryTypeSpace

variable {L : Signature.{u, v, w}} {theory : Theory L}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}

/-- A theory type space is compact as a closed subspace of a product of
truth-value intervals. -/
instance compactSpace :
    CompactSpace (TheoryTypeSpace.{u, v, w, x} theory domain) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- A theory type space is Hausdorff. -/
instance t2Space : T2Space (TheoryTypeSpace.{u, v, w, x} theory domain) :=
  inferInstance

/-- A realization in a model of the theory determines a point of its type
space. -/
def realizedType
    (realization : TheoryRealization.{u, v, w, x} theory domain) :
    TheoryTypeSpace.{u, v, w, x} theory domain :=
  ⟨realization.profile, subset_closure (Set.mem_range_self realization)⟩

@[simp]
theorem realizedType_apply
    (realization : TheoryRealization.{u, v, w, x} theory domain)
    (formula : ParameterizedFormula L (ParameterFreeNames L) domain) :
    (realizedType realization).1 formula =
      formula.value realization.model
        (parameterFreeInterpretation realization.model) realization.tuple :=
  rfl

/-- Realizations in models of the theory are dense in its type space. -/
theorem denseRange_realizedType :
    DenseRange (realizedType :
      TheoryRealization.{u, v, w, x} theory domain →
        TheoryTypeSpace.{u, v, w, x} theory domain) := by
  rw [DenseRange, Subtype.dense_iff]
  intro profile hprofile
  have himage :
      ((fun type : TheoryTypeSpace.{u, v, w, x} theory domain ↦ type.1) ''
        Set.range (realizedType :
          TheoryRealization.{u, v, w, x} theory domain →
            TheoryTypeSpace.{u, v, w, x} theory domain)) =
        Set.range (TheoryRealization.profile :
          TheoryRealization.{u, v, w, x} theory domain →
            CompleteTypeProfile L (ParameterFreeNames L) domain) := by
    ext value
    constructor
    · rintro ⟨_, ⟨realization, rfl⟩, rfl⟩
      exact ⟨realization, rfl⟩
    · rintro ⟨realization, rfl⟩
      exact ⟨realizedType realization, ⟨realization, rfl⟩, rfl⟩
  rw [himage]
  exact hprofile

/-- An ultrafilter on the ambient profile space supported on profiles
realized in models of the theory and converging to the given type. -/
def realizingUltrafilter
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    Ultrafilter (CompleteTypeProfile L (ParameterFreeNames L) domain) :=
  Classical.choose (mem_closure_iff_ultrafilter.mp type.2)

/-- The realizing ultrafilter is supported on profiles from models of the
theory. -/
theorem range_mem_realizingUltrafilter
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    Set.range (TheoryRealization.profile :
      TheoryRealization.{u, v, w, x} theory domain →
        CompleteTypeProfile L (ParameterFreeNames L) domain) ∈
      realizingUltrafilter type :=
  (Classical.choose_spec (mem_closure_iff_ultrafilter.mp type.2)).1

/-- The realizing ultrafilter converges to the chosen profile. -/
theorem realizingUltrafilter_le_nhds
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    (realizingUltrafilter type :
      Filter (CompleteTypeProfile L (ParameterFreeNames L) domain)) ≤
        nhds type.1 :=
  (Classical.choose_spec (mem_closure_iff_ultrafilter.mp type.2)).2

/-- A type-space point implies that at least one realization in a model of
the theory exists. -/
theorem nonempty_theoryRealization
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    Nonempty (TheoryRealization.{u, v, w, x} theory domain) := by
  exact Set.range_nonempty_iff_nonempty.mp
    (Set.Nonempty.of_closure (s := Set.range
      (TheoryRealization.profile :
        TheoryRealization.{u, v, w, x} theory domain →
          CompleteTypeProfile L (ParameterFreeNames L) domain))
      ⟨type.1, type.2⟩)

/-- Choose a theory realization for a profile when it is realized, and an
arbitrary theory realization off the supporting set. -/
def realizationForProfile
    (type : TheoryTypeSpace.{u, v, w, x} theory domain)
    (profile : CompleteTypeProfile L (ParameterFreeNames L) domain) :
    TheoryRealization.{u, v, w, x} theory domain := by
  classical
  exact if hprofile : profile ∈ Set.range
      (TheoryRealization.profile :
        TheoryRealization.{u, v, w, x} theory domain →
          CompleteTypeProfile L (ParameterFreeNames L) domain) then
    Classical.choose hprofile
  else
    Classical.choice (nonempty_theoryRealization type)

/-- On the supporting set, the chosen realization has exactly its index
profile. -/
theorem profile_realizationForProfile_eventuallyEq
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    (fun profile : CompleteTypeProfile L (ParameterFreeNames L) domain ↦
      (realizationForProfile type profile).profile)
        =ᶠ[realizingUltrafilter type]
        (fun profile ↦ profile) := by
  filter_upwards [range_mem_realizingUltrafilter type] with profile hprofile
  simp only [realizationForProfile, dif_pos hprofile]
  exact Classical.choose_spec hprofile

/-- Profiles of the chosen coordinate realizations converge pointwise to the
given theory type. -/
theorem tendsto_profile_realizationForProfile
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    Tendsto
      (fun profile : CompleteTypeProfile L (ParameterFreeNames L) domain ↦
        (realizationForProfile type profile).profile)
      (realizingUltrafilter type) (nhds type.1) := by
  apply Tendsto.congr'
    (profile_realizationForProfile_eventuallyEq type).symm
  simpa only [tendsto_id] using realizingUltrafilter_le_nhds type

/-- The completed varying-model reduced product selected by a theory type. -/
def realizingModel
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :=
  ReducedProduct.completedReducedProduct (realizingUltrafilter type)
    (fun profile ↦ (realizationForProfile type profile).model)

/-- The tuple in the realizing reduced product represented by the chosen
coordinate tuples. -/
def realizingTuple
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    (realizingModel type).toPrestructure.Assignment domain :=
  (ReducedProduct.rawPrestructure (realizingUltrafilter type)
    (fun profile ↦ (realizationForProfile type profile).model))
      |>.completionEmbedding.mapAssignment
        (fun i profile ↦ (realizationForProfile type profile).tuple i)

/-- The explicitly selected realizing reduced product is still a model of
the original theory. -/
theorem realizingModel_models
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    Theory.Models theory (realizingModel type).toPrestructure := by
  apply Theory.models_completedReducedProduct
  intro profile
  exact (realizationForProfile type profile).models

/-- Every point of `TheoryTypeSpace` is exactly the complete profile of its
canonical tuple in an explicit model of the theory. -/
theorem profile_realizingTuple
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    realizedCompleteTypeProfile (realizingModel type).toPrestructure
        (parameterFreeInterpretation (realizingModel type).toPrestructure)
        (realizingTuple type) =
      type.1 := by
  funext formula
  rw [realizedCompleteTypeProfile_apply]
  unfold realizingModel realizingTuple
  rw [formula.value_completedReducedProduct_parameterFree
    (realizingUltrafilter type)
    (fun profile ↦ (realizationForProfile type profile).model)
    (fun profile ↦ (realizationForProfile type profile).tuple)]
  apply Ultralimit.eq_of_tendsto
  exact (continuous_apply formula).continuousAt.tendsto.comp
    (tendsto_profile_realizationForProfile type)

/-- A satisfiable theory has a nonempty type space in every finite typed
context. -/
theorem nonempty_of_satisfiable
    (hsatisfiable : Theory.SatisfiableIn.{u, v, w, x} theory) :
    Nonempty (TheoryTypeSpace.{u, v, w, x} theory domain) := by
  obtain ⟨M, hM⟩ := hsatisfiable
  let tuple : M.Assignment domain :=
    fun i ↦ Classical.choice (M.carrierNonempty (domain i))
  exact ⟨realizedType ⟨M, hM, tuple⟩⟩

/-- Evaluation at one parameter-free formula coordinate. -/
def evaluation (formula : ParameterizedFormula L (ParameterFreeNames L) domain)
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) : TruthValue :=
  type.1 formula

/-- Every formula coordinate is continuous in the logic topology. -/
theorem continuous_evaluation
    (formula : ParameterizedFormula L (ParameterFreeNames L) domain) :
    Continuous (evaluation (theory := theory) formula) :=
  (continuous_apply formula).comp continuous_subtype_val

/-- Logic-topology convergence is pointwise convergence on all
parameter-free formula coordinates. -/
theorem tendsto_iff_pointwise
    {I : Type*} {l : Filter I}
    {types : I → TheoryTypeSpace.{u, v, w, x} theory domain}
    {type : TheoryTypeSpace.{u, v, w, x} theory domain} :
    Tendsto types l (nhds type) ↔
      ∀ formula : ParameterizedFormula L (ParameterFreeNames L) domain,
        Tendsto (fun i ↦ evaluation formula (types i)) l
          (nhds (evaluation formula type)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  rfl

/-- Restrict a theory type along a typed map of its object variables. -/
def variableRestriction (map : Context.Renaming domain otherDomain) :
    TheoryTypeSpace.{u, v, w, x} theory otherDomain →
      TheoryTypeSpace.{u, v, w, x} theory domain := by
  intro type
  refine ⟨CompleteTypeProfile.restrictVariables map type.1, ?_⟩
  have hclosureImage :
      CompleteTypeProfile.restrictVariables map type.1 ∈
        closure (CompleteTypeProfile.restrictVariables map ''
          Set.range (TheoryRealization.profile :
            TheoryRealization.{u, v, w, x} theory otherDomain →
              CompleteTypeProfile L (ParameterFreeNames L) otherDomain)) :=
    image_closure_subset_closure_image
      (CompleteTypeSpace.continuous_restrictVariables
        (L := L) (Parameters := ParameterFreeNames L) map)
      ⟨type.1, type.2, rfl⟩
  apply closure_mono (s :=
      CompleteTypeProfile.restrictVariables map ''
        Set.range (TheoryRealization.profile :
          TheoryRealization.{u, v, w, x} theory otherDomain →
            CompleteTypeProfile L (ParameterFreeNames L) otherDomain))
    (t := Set.range (TheoryRealization.profile :
      TheoryRealization.{u, v, w, x} theory domain →
        CompleteTypeProfile L (ParameterFreeNames L) domain)) ?_ hclosureImage
  rintro _ ⟨_, ⟨realization, rfl⟩, rfl⟩
  exact ⟨realization.pullVariables map,
    TheoryRealization.profile_pullVariables map realization⟩

/-- Variable restriction on a theory type space is continuous. -/
theorem continuous_variableRestriction
    (map : Context.Renaming domain otherDomain) :
    Continuous (variableRestriction (theory := theory) map) := by
  apply continuous_induced_rng.2
  exact (CompleteTypeSpace.continuous_restrictVariables
    (L := L) (Parameters := ParameterFreeNames L) map).comp
      continuous_subtype_val

@[simp]
theorem variableRestriction_realizedType
    (map : Context.Renaming domain otherDomain)
    (realization : TheoryRealization.{u, v, w, x} theory otherDomain) :
    variableRestriction map (realizedType realization) =
      realizedType (realization.pullVariables map) := by
  apply Subtype.ext
  exact (TheoryRealization.profile_pullVariables map realization).symm

/-- Variable restriction is surjective when the renaming admits assignment
extensions in every model of the theory. -/
theorem variableRestriction_surjective_of_hasAssignmentExtension
    (map : Context.Renaming domain otherDomain)
    (hmap : ∀ (M : Prestructure.{u, v, w, x} L),
      Theory.Models theory M → map.HasAssignmentExtension M.Carrier) :
    Function.Surjective
      (variableRestriction (theory := theory) map :
        TheoryTypeSpace.{u, v, w, x} theory otherDomain →
          TheoryTypeSpace.{u, v, w, x} theory domain) := by
  let restriction :=
    (variableRestriction (theory := theory) map :
      TheoryTypeSpace.{u, v, w, x} theory otherDomain →
        TheoryTypeSpace.{u, v, w, x} theory domain)
  have hclosed : IsClosed (Set.range restriction) :=
    (isCompact_range
      (continuous_variableRestriction (theory := theory) map)).isClosed
  have hrealized :
      Set.range (realizedType :
        TheoryRealization.{u, v, w, x} theory domain →
          TheoryTypeSpace.{u, v, w, x} theory domain) ⊆
        Set.range restriction := by
    rintro _ ⟨realization, rfl⟩
    obtain ⟨extension, hextension⟩ :=
      hmap realization.model realization.models realization.tuple
    let extended : TheoryRealization.{u, v, w, x} theory otherDomain :=
      ⟨realization.model, realization.models, extension⟩
    refine ⟨realizedType extended, ?_⟩
    change variableRestriction map (realizedType extended) =
      realizedType realization
    rw [variableRestriction_realizedType]
    apply Subtype.ext
    change realizedCompleteTypeProfile realization.model
        (parameterFreeInterpretation realization.model)
        (map.pullAssignment extension) =
      realizedCompleteTypeProfile realization.model
        (parameterFreeInterpretation realization.model) realization.tuple
    exact congrArg
      (realizedCompleteTypeProfile realization.model
        (parameterFreeInterpretation realization.model)) hextension
  intro target
  have htype : (closure
      (Set.range (realizedType :
        TheoryRealization.{u, v, w, x} theory domain →
          TheoryTypeSpace.{u, v, w, x} theory domain))) target := by
    rw [(denseRange_realizedType
      (theory := theory) (domain := domain)).closure_eq]
    exact Set.mem_univ target
  have : (closure (Set.range restriction)) target :=
    closure_mono hrealized htype
  rw [hclosed.closure_eq] at this
  exact this

/-- Project a theory type on a context with a finite prepended block to its
suffix coordinates. -/
def suffixVariableRestriction
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    TheoryTypeSpace.{u, v, w, x} theory
        (Context.prepend (Context.sorts prefixDomain) suffixDomain) →
      TheoryTypeSpace.{u, v, w, x} theory suffixDomain :=
  variableRestriction
    (fun var ↦ var.prependSuffix (Context.sorts prefixDomain))

/-- Split-context projection on theory type spaces is continuous. -/
theorem continuous_suffixVariableRestriction
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    Continuous (suffixVariableRestriction (theory := theory)
      prefixDomain suffixDomain) :=
  continuous_variableRestriction
    (fun var ↦ var.prependSuffix (Context.sorts prefixDomain))

/-- Every theory type on a suffix context extends after finitely many object
variables are prepended. -/
theorem suffixVariableRestriction_surjective
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    Function.Surjective
      (suffixVariableRestriction (theory := theory)
        prefixDomain suffixDomain :
        TheoryTypeSpace.{u, v, w, x} theory
            (Context.prepend (Context.sorts prefixDomain) suffixDomain) →
          TheoryTypeSpace.{u, v, w, x} theory suffixDomain) := by
  refine variableRestriction_surjective_of_hasAssignmentExtension
    ((fun var ↦ var.prependSuffix (Context.sorts prefixDomain)) :
      Context.Renaming suffixDomain
        (Context.prepend (Context.sorts prefixDomain) suffixDomain)) ?_
  intro (M : Prestructure.{u, v, w, x} L) hM
  exact Context.Renaming.prependSuffix_hasAssignmentExtension
    M prefixDomain suffixDomain

end TheoryTypeSpace

end

end ContinuousLogic
