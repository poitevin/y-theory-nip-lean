import ContinuousLogic.Types.Complete
import Mathlib.Topology.Compactness.Compact

/-!
# Logic topology on complete type profiles

For a prestructure and a sortwise interpretation of named parameters, the
complete type space in a fixed finite object context is the pointwise closure
of all realized complete profiles.  Since the coordinates range over every
parameterized formula, this is the full logic topology rather than the local
one-formula profile topology used by `norm_formula`.

This construction yields compact Hausdorff spaces, continuous formula
coordinates, and continuous surjective restriction maps.  The later semantic
compactness bridge will identify these closure points with BBHU condition
types realized in elementary extensions.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

universe u v w x z q

/-- The complete type space over a parameter interpretation, represented as
the pointwise closure of all complete profiles realized in the structure. -/
def CompleteTypeSpace
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (domain : Context L arity) :=
  closure (Set.range (realizedCompleteTypeProfile M parameter :
    M.Assignment domain → CompleteTypeProfile L Parameters domain))

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- A complete type space is compact as a closed subspace of a product of
compact truth-value intervals. -/
instance compactSpace (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    CompactSpace (CompleteTypeSpace M parameter domain) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- A complete type space is Hausdorff. -/
instance t2Space (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    T2Space (CompleteTypeSpace M parameter domain) :=
  inferInstance

/-- Complete types are extensional in their formula-value coordinates. -/
@[ext]
theorem ext {M : Prestructure.{u, v, w, x} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    {first second : CompleteTypeSpace M parameter domain}
    (h : ∀ formula, first.1 formula = second.1 formula) : first = second := by
  apply Subtype.ext
  funext formula
  exact h formula

/-- A tuple determines its realized point in the complete type space. -/
def realizedType (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) : CompleteTypeSpace M parameter domain :=
  ⟨realizedCompleteTypeProfile M parameter tuple,
    subset_closure (Set.mem_range_self tuple)⟩

/-- Every complete type space is nonempty. -/
instance nonempty (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Nonempty (CompleteTypeSpace M parameter domain) :=
  ⟨realizedType M parameter
    (fun i ↦ Classical.choice (M.carrierNonempty (domain i)))⟩

@[simp]
theorem realizedType_apply
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain)
    (formula : ParameterizedFormula L Parameters domain) :
    (realizedType M parameter tuple).1 formula =
      formula.value M parameter tuple :=
  rfl

/-- Realized types are dense in the complete type space. -/
theorem denseRange_realizedType
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    DenseRange (realizedType M parameter :
      M.Assignment domain → CompleteTypeSpace M parameter domain) := by
  rw [DenseRange, Subtype.dense_iff]
  intro profile hprofile
  have himage :
      ((fun type : CompleteTypeSpace M parameter domain ↦
          (type : CompleteTypeProfile L Parameters domain)) ''
        Set.range (realizedType M parameter)) =
        Set.range (realizedCompleteTypeProfile M parameter) := by
    ext value
    constructor
    · rintro ⟨_, ⟨tuple, rfl⟩, rfl⟩
      exact ⟨tuple, rfl⟩
    · rintro ⟨tuple, rfl⟩
      exact ⟨realizedType M parameter tuple, ⟨tuple, rfl⟩, rfl⟩
  rw [himage]
  exact hprofile

/-- Evaluation at one parameterized formula. -/
def evaluation {M : Prestructure.{u, v, w, x} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    (formula : ParameterizedFormula L Parameters domain)
    (type : CompleteTypeSpace M parameter domain) : TruthValue :=
  type.1 formula

/-- Every formula-evaluation coordinate is continuous. -/
theorem continuous_evaluation
    {M : Prestructure.{u, v, w, x} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    (formula : ParameterizedFormula L Parameters domain) :
    Continuous (evaluation (M := M) (parameter := parameter) formula) :=
  (continuous_apply formula).comp continuous_subtype_val

/-- Convergence in the logic topology is exactly pointwise convergence of
all parameterized formula values. -/
theorem tendsto_iff_pointwise
    {M : Prestructure.{u, v, w, x} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    {I : Type*} {l : Filter I}
    {types : I → CompleteTypeSpace M parameter domain}
    {type : CompleteTypeSpace M parameter domain} :
    Tendsto types l (nhds type) ↔
      ∀ formula : ParameterizedFormula L Parameters domain,
        Tendsto (fun i ↦ evaluation formula (types i)) l
          (nhds (evaluation formula type)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  rfl

/-- Restriction of complete profiles is continuous for the pointwise product
topologies. -/
theorem continuous_restrictParameters
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort) :
    Continuous (CompleteTypeProfile.restrictParameters
      (L := L) (domain := domain) map) := by
  apply continuous_pi
  intro formula
  exact continuous_apply (formula.reindexParameters map)

/-- Restriction of parameter names sends complete types to complete types. -/
def parameterRestriction
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    CompleteTypeSpace M parameter domain →
      CompleteTypeSpace M
        (fun sort name ↦ parameter sort (map sort name)) domain := by
  intro type
  refine ⟨CompleteTypeProfile.restrictParameters
    (L := L) (domain := domain) map type.1, ?_⟩
  have hclosureImage :
      CompleteTypeProfile.restrictParameters
          (L := L) (domain := domain) map type.1 ∈
        closure (CompleteTypeProfile.restrictParameters
          (L := L) (domain := domain) map ''
            Set.range (realizedCompleteTypeProfile M parameter)) :=
    image_closure_subset_closure_image
      (continuous_restrictParameters (L := L) (domain := domain) map)
      ⟨type.1, type.2, rfl⟩
  apply closure_mono (s :=
      CompleteTypeProfile.restrictParameters
        (L := L) (domain := domain) map ''
          Set.range (realizedCompleteTypeProfile M parameter))
    (t := Set.range (realizedCompleteTypeProfile M
      (fun sort name ↦ parameter sort (map sort name)))) ?_ hclosureImage
  rintro _ ⟨_, ⟨tuple, rfl⟩, rfl⟩
  exact ⟨tuple,
    (CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile
      map M parameter tuple).symm⟩

/-- Parameter restriction is continuous. -/
theorem continuous_parameterRestriction
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Continuous (parameterRestriction (domain := domain) map M parameter) := by
  apply continuous_induced_rng.2
  exact (continuous_restrictParameters
    (L := L) (domain := domain) map).comp continuous_subtype_val

@[simp]
theorem parameterRestriction_realizedType
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    parameterRestriction (domain := domain) map M parameter
        (realizedType M parameter tuple) =
      realizedType M
        (fun sort name ↦ parameter sort (map sort name)) tuple := by
  apply Subtype.ext
  exact CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile
    map M parameter tuple

/-- Parameter restriction is surjective.  Its compact image is closed and
contains the dense set of realized types in the smaller parameter space. -/
theorem parameterRestriction_surjective
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Function.Surjective
      (parameterRestriction (domain := domain) map M parameter) := by
  let restriction := parameterRestriction (domain := domain) map M parameter
  have hclosed : IsClosed (Set.range restriction) :=
    (isCompact_range
      (continuous_parameterRestriction (domain := domain) map M parameter)).isClosed
  have hrealized :
      Set.range (realizedType M
        (fun sort name ↦ parameter sort (map sort name)) :
          M.Assignment domain → CompleteTypeSpace M
            (fun sort name ↦ parameter sort (map sort name)) domain) ⊆
        Set.range restriction := by
    rintro _ ⟨tuple, rfl⟩
    exact ⟨realizedType M parameter tuple,
      parameterRestriction_realizedType map M parameter tuple⟩
  intro type
  have htype : type ∈ closure
      (Set.range (realizedType M
        (fun sort name ↦ parameter sort (map sort name)) :
          M.Assignment domain → CompleteTypeSpace M
            (fun sort name ↦ parameter sort (map sort name)) domain)) := by
    rw [(denseRange_realizedType M
      (fun sort name ↦ parameter sort (map sort name))).closure_eq]
    exact Set.mem_univ type
  have : type ∈ closure (Set.range restriction) :=
    closure_mono hrealized htype
  rw [hclosed.closure_eq] at this
  exact this

end CompleteTypeSpace

end

end ContinuousLogic
