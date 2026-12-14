import ContinuousLogic.Types.Realization
import ContinuousLogic.Syntax.FiniteQuantification
import ContinuousLogic.Elementary.ParameterExtension
import ContinuousLogic.Elementary.RegularEnlargement
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Topology.Order.Compact

/-!
# The intrinsic metric as a compact fiber of joint types

This module implements the representation underlying CL-18.  A pair of types is
lifted to the compact fiber of complete types in the doubled variable
context.  The cost of a joint type is the maximum of its coordinatewise
metric-formula values, rescaled by the declared sort bounds.
-/

namespace ContinuousLogic

noncomputable section

open Cardinal Filter Set TopologicalSpace
open scoped NNReal Topology

universe u v w x y z q

namespace Context

/-- Put two copies of one finite typed context next to each other. -/
def double {L : Signature.{u, v, w}} {arity : ℕ}
    (domain : Context L arity) :
    Context L (arity + (sorts domain).length) :=
  prepend (sorts domain) domain

/-- Include variables into the left block of the doubled context. -/
def leftDoubleRenaming {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} : Renaming domain (double domain) :=
  fun var ↦ var.inSortsPrepend (suffix := domain)

/-- Include variables into the right block of the doubled context. -/
def rightDoubleRenaming {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} : Renaming domain (double domain) :=
  fun var ↦ var.prependSuffix (sorts domain)

/-- Concatenate two assignments in the doubled context. -/
def doubleAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ}
    (domain : Context L arity) (left right : M.Assignment domain) :
    M.Assignment (double domain) :=
  prependSortsAssignment M domain left domain right

@[simp]
theorem leftDoubleRenaming_lookup_doubleAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity : ℕ} (domain : Context L arity)
    (left right : M.Assignment domain) {sort : L.SortType}
    (var : Variable domain sort) :
    (leftDoubleRenaming var).lookup
        (doubleAssignment M domain left right) = var.lookup left := by
  exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
    M domain left domain right var

@[simp]
theorem rightDoubleRenaming_lookup_doubleAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity : ℕ} (domain : Context L arity)
    (left right : M.Assignment domain) {sort : L.SortType}
    (var : Variable domain sort) :
    (rightDoubleRenaming var).lookup
        (doubleAssignment M domain left right) = var.lookup right := by
  exact Context.Variable.lookup_prependSuffix_prependSortsAssignment
    M domain left domain right var

end Context

@[simp]
theorem tupleNNDist_self {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)] {arity : ℕ}
    {domain : Context L arity} (tuple : Assignment Carrier domain) :
    tupleNNDist Carrier tuple tuple = 0 := by
  simp [tupleNNDist]

theorem tupleNNDist_comm {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)] {arity : ℕ}
    {domain : Context L arity} (first second : Assignment Carrier domain) :
    tupleNNDist Carrier first second = tupleNNDist Carrier second first := by
  unfold tupleNNDist
  apply Finset.sup_congr rfl
  intro i hi
  exact nndist_comm _ _

/-- Pulling tuples back along a variable renaming cannot increase their
finite sup distance. -/
theorem tupleNNDist_pullAssignment_le {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)]
    {arity otherArity : ℕ} {domain : Context L arity}
    {otherDomain : Context L otherArity}
    (map : Context.Renaming domain otherDomain)
    (first second : Assignment Carrier otherDomain) :
    tupleNNDist Carrier (map.pullAssignment first)
        (map.pullAssignment second) ≤
      tupleNNDist Carrier first second := by
  have hvariable {sort : L.SortType}
      (var : Context.Variable otherDomain sort) :
      nndist (var.lookup first) (var.lookup second) ≤
        tupleNNDist Carrier first second := by
    cases var with
    | ofIndex j => exact nndist_le_tupleNNDist Carrier first second j
  unfold tupleNNDist
  apply Finset.sup_le
  intro i hi
  exact hvariable (map (.ofIndex i))

/-- The finite sup distance on typed tuples satisfies the triangle
inequality. -/
theorem tupleNNDist_triangle {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)] {arity : ℕ}
    {domain : Context L arity}
    (first middle last : Assignment Carrier domain) :
    tupleNNDist Carrier first last ≤
      tupleNNDist Carrier first middle + tupleNNDist Carrier middle last := by
  unfold tupleNNDist
  apply Finset.sup_le
  intro i hi
  exact (nndist_triangle (first i) (middle i) (last i)).trans
    (add_le_add
      (Finset.le_sup (f := fun j : Fin arity ↦ nndist (first j) (middle j)) hi)
      (Finset.le_sup (f := fun j : Fin arity ↦ nndist (middle j) (last j)) hi))

/-- A structure embedding preserves the finite sup distance on typed tuples.
-/
theorem Embedding.tupleNNDist_mapAssignment
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : Embedding M N) {arity : ℕ}
    {domain : Context L arity} (first second : M.Assignment domain) :
    tupleNNDist N.Carrier
        (embedding.mapAssignment first) (embedding.mapAssignment second) =
      tupleNNDist M.Carrier first second := by
  unfold tupleNNDist
  apply Finset.sup_congr rfl
  intro i hi
  exact embedding.isometry (domain i) |>.nndist_eq (first i) (second i)

theorem Structure.assignment_eq_of_tupleNNDist_eq_zero
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    {arity : ℕ} {domain : Context L arity}
    {first second : M.toPrestructure.Assignment domain}
    (hzero : tupleNNDist M.Carrier first second = 0) : first = second := by
  funext i
  apply M.eq_of_nndist_eq_zero
  apply le_antisymm
  · exact (nndist_le_tupleNNDist M.Carrier first second i).trans_eq hzero
  · exact bot_le

namespace TruthValue

/-- Regard a nonnegative truth value as a nonnegative real. -/
def toNNReal (value : TruthValue) : ℝ≥0 :=
  ⟨value, value.property.1⟩

@[simp]
theorem coe_toNNReal (value : TruthValue) :
    (TruthValue.toNNReal value : ℝ) = (value : ℝ) :=
  rfl

/-- The truth-value-to-nonnegative-real inclusion is continuous. -/
theorem continuous_toNNReal : Continuous toNNReal := by
  apply continuous_induced_rng.2
  exact continuous_subtype_val

end TruthValue

namespace TupleVariableSource

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity} {sort : L.SortType}

/-- Reindex the object variables of a typed formula source. -/
def reindexVariables
    (source : TupleVariableSource domain Parameters sort)
    (map : Context.Renaming domain otherDomain) :
    TupleVariableSource otherDomain Parameters sort :=
  match source with
  | .variable var => .variable (map var)
  | .parameter name => .parameter name

@[simp]
theorem value_reindexVariables
    (source : TupleVariableSource domain Parameters sort)
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (tuple : M.Assignment otherDomain) :
    (source.reindexVariables map).value M parameter tuple =
      source.value M parameter
        (fun i ↦ (map (.ofIndex i)).lookup tuple) := by
  cases source with
  | «variable» var => cases var; rfl
  | parameter name => rfl

/-- Changing only the object tuple moves one selected formula variable by at
most the object-tuple sup distance. -/
theorem nndist_value_le_tupleNNDist
    (source : TupleVariableSource domain Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (first second : M.Assignment domain) :
    nndist (source.value M parameter first)
        (source.value M parameter second) ≤
      tupleNNDist M.Carrier first second := by
  cases source with
  | «variable» var =>
      cases var with
      | ofIndex i => exact nndist_le_tupleNNDist M.Carrier first second i
  | parameter name =>
      change nndist (parameter _ name) (parameter _ name) ≤ _
      rw [nndist_self]
      exact bot_le

end TupleVariableSource

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Reindex the object coordinates of a parameterized formula. -/
def reindexVariables
    (formula : ParameterizedFormula L Parameters domain)
    (map : Context.Renaming domain otherDomain) :
    ParameterizedFormula L Parameters otherDomain where
  formulaArity := formula.formulaArity
  formulaDomain := formula.formulaDomain
  source := fun i ↦ (formula.source i).reindexVariables map
  formula := formula.formula

@[simp]
theorem value_reindexVariables
    (formula : ParameterizedFormula L Parameters domain)
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment otherDomain) :
    (formula.reindexVariables map).value M parameter tuple =
      formula.value M parameter
        (fun i ↦ (map (.ofIndex i)).lookup tuple) := by
  unfold value assignment
  congr 1
  funext i
  exact TupleVariableSource.value_reindexVariables
    (formula.source i) map M parameter tuple

/-- The formula assignment selected from two object tuples is no farther
apart than those object tuples: named parameters contribute zero distance.
-/
theorem assignmentNNDist_le_tupleNNDist
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (first second : M.Assignment domain) :
    tupleNNDist M.Carrier (formula.assignment M parameter first)
        (formula.assignment M parameter second) ≤
      tupleNNDist M.Carrier first second := by
  unfold tupleNNDist
  apply Finset.sup_le
  intro i hi
  exact (formula.source i).nndist_value_le_tupleNNDist
    M parameter first second

/-- The syntactic formula control bounds a parameterized formula directly in
the object-tuple sup distance. -/
theorem nndist_value_le
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (first second : M.Assignment domain) :
    nndist (formula.value M parameter first)
        (formula.value M parameter second) ≤
      formula.formula.modulus (tupleNNDist M.Carrier first second) := by
  exact (formula.formula.modulus_controls M
    (formula.assignment M parameter first)
    (formula.assignment M parameter second)).trans
      (formula.formula.modulus.monotone
        (formula.assignmentNNDist_le_tupleNNDist M parameter first second))

end ParameterizedFormula

namespace CompleteTypeProfile

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}

/-- Restrict a complete profile along a typed variable renaming. -/
def restrictVariables (map : Context.Renaming domain otherDomain) :
    CompleteTypeProfile L Parameters otherDomain →
      CompleteTypeProfile L Parameters domain :=
  fun profile formula ↦ profile (formula.reindexVariables map)

@[simp]
theorem restrictVariables_realizedCompleteTypeProfile
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment otherDomain) :
    restrictVariables map (realizedCompleteTypeProfile M parameter tuple) =
      realizedCompleteTypeProfile M parameter
        (fun i ↦ (map (.ofIndex i)).lookup tuple) := by
  funext formula
  exact formula.value_reindexVariables map M parameter tuple

end CompleteTypeProfile

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Variable restriction is continuous in the pointwise profile topology. -/
theorem continuous_restrictVariables
    (map : Context.Renaming domain otherDomain) :
    Continuous (CompleteTypeProfile.restrictVariables map :
      CompleteTypeProfile L Parameters otherDomain →
        CompleteTypeProfile L Parameters domain) := by
  apply continuous_pi
  intro formula
  exact continuous_apply (formula.reindexVariables map)

/-- Restrict a complete type along a typed map of its object variables. -/
def variableRestriction
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    CompleteTypeSpace M parameter otherDomain →
      CompleteTypeSpace M parameter domain := by
  intro type
  refine ⟨CompleteTypeProfile.restrictVariables map type.1, ?_⟩
  have hclosureImage :
      CompleteTypeProfile.restrictVariables map type.1 ∈
        closure (CompleteTypeProfile.restrictVariables map ''
          Set.range (realizedCompleteTypeProfile M parameter :
            M.Assignment otherDomain →
              CompleteTypeProfile L Parameters otherDomain)) :=
    image_closure_subset_closure_image
      (continuous_restrictVariables
        (L := L) (Parameters := Parameters) map)
      ⟨type.1, type.2, rfl⟩
  apply closure_mono (s :=
      CompleteTypeProfile.restrictVariables map ''
        Set.range (realizedCompleteTypeProfile M parameter :
          M.Assignment otherDomain →
            CompleteTypeProfile L Parameters otherDomain))
    (t := Set.range (realizedCompleteTypeProfile M parameter :
      M.Assignment domain → CompleteTypeProfile L Parameters domain)) ?_
    hclosureImage
  rintro _ ⟨_, ⟨tuple, rfl⟩, rfl⟩
  exact ⟨(fun i ↦ (map (.ofIndex i)).lookup tuple),
    (CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile
      map M parameter tuple).symm⟩

/-- Variable restriction is continuous. -/
theorem continuous_variableRestriction
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Continuous (variableRestriction map M parameter) := by
  apply continuous_induced_rng.2
  exact (continuous_restrictVariables
    (L := L) (Parameters := Parameters) map).comp continuous_subtype_val

@[simp]
theorem variableRestriction_realizedType
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment otherDomain) :
    variableRestriction map M parameter (realizedType M parameter tuple) =
      realizedType M parameter
        (fun i ↦ (map (.ofIndex i)).lookup tuple) := by
  apply Subtype.ext
  change CompleteTypeProfile.restrictVariables map
      (realizedCompleteTypeProfile M parameter tuple) = _
  exact CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile
    map M parameter tuple

/-- Variable restriction is surjective whenever every assignment on the
smaller context extends along the variable renaming.  This exact structural
criterion excludes noninjective renamings that identify object variables. -/
theorem variableRestriction_surjective_of_hasAssignmentExtension
    (map : Context.Renaming domain otherDomain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (hmap : map.HasAssignmentExtension M.Carrier) :
    Function.Surjective (variableRestriction map M parameter) := by
  let restriction := variableRestriction map M parameter
  have hclosed : IsClosed (Set.range restriction) :=
    (isCompact_range
      (continuous_variableRestriction map M parameter)).isClosed
  have hrealized :
      Set.range (realizedType M parameter :
        M.Assignment domain → CompleteTypeSpace M parameter domain) ⊆
        Set.range restriction := by
    rintro _ ⟨tuple, rfl⟩
    obtain ⟨extension, hextension⟩ := hmap tuple
    refine ⟨realizedType M parameter extension, ?_⟩
    change variableRestriction map M parameter
        (realizedType M parameter extension) = realizedType M parameter tuple
    rw [variableRestriction_realizedType]
    exact congrArg (realizedType M parameter) hextension
  intro type
  have htype : type ∈ closure
      (Set.range (realizedType M parameter :
        M.Assignment domain → CompleteTypeSpace M parameter domain)) := by
    rw [(denseRange_realizedType M parameter).closure_eq]
    exact Set.mem_univ type
  have : type ∈ closure (Set.range restriction) :=
    closure_mono hrealized htype
  rw [hclosed.closure_eq] at this
  exact this

/-- Restrict a type on a context with a finite prepended block to the suffix
coordinates. -/
def suffixVariableRestriction
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    CompleteTypeSpace M parameter
        (Context.prepend (Context.sorts prefixDomain) suffixDomain) →
      CompleteTypeSpace M parameter suffixDomain :=
  variableRestriction
    (fun var ↦ var.prependSuffix (Context.sorts prefixDomain)) M parameter

/-- Restriction from a prepended context to its suffix is continuous. -/
theorem continuous_suffixVariableRestriction
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Continuous
      (suffixVariableRestriction prefixDomain suffixDomain M parameter) :=
  continuous_variableRestriction
    (fun var ↦ var.prependSuffix (Context.sorts prefixDomain)) M parameter

/-- Restricting a realized concatenated tuple recovers the realized type of
its suffix block. -/
@[simp]
theorem suffixVariableRestriction_realizedType_prependSortsAssignment
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (prefixTuple : M.Assignment prefixDomain)
    (suffixTuple : M.Assignment suffixDomain) :
    suffixVariableRestriction prefixDomain suffixDomain M parameter
        (realizedType M parameter
          (Context.prependSortsAssignment M prefixDomain prefixTuple
            suffixDomain suffixTuple)) =
      realizedType M parameter suffixTuple := by
  unfold suffixVariableRestriction
  rw [variableRestriction_realizedType]
  apply congrArg (realizedType M parameter)
  funext i
  exact Context.Variable.lookup_prependSuffix_prependSortsAssignment
    M prefixDomain prefixTuple suffixDomain suffixTuple (.ofIndex i)

/-- Every complete type on a suffix context extends to a complete type after
finitely many variables are prepended. -/
theorem suffixVariableRestriction_surjective
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Function.Surjective
      (suffixVariableRestriction prefixDomain suffixDomain M parameter) := by
  apply variableRestriction_surjective_of_hasAssignmentExtension
  exact Context.Renaming.prependSuffix_hasAssignmentExtension
    M prefixDomain suffixDomain

/-- Variable restriction commutes with taking the type of a tuple in an
elementary extension. -/
@[simp]
theorem variableRestriction_typeOfElementaryExtension
    (map : Context.Renaming domain otherDomain)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : N.Assignment otherDomain) :
    variableRestriction map M parameter
        (typeOfElementaryExtension (parameter := parameter)
          embedding tuple) =
      typeOfElementaryExtension (parameter := parameter) embedding
        (fun i ↦ (map (.ofIndex i)).lookup tuple) := by
  apply Subtype.ext
  change CompleteTypeProfile.restrictVariables map
      (realizedCompleteTypeProfile N
        (fun sort name ↦ embedding sort (parameter sort name)) tuple) = _
  exact CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile
    map N (fun sort name ↦ embedding sort (parameter sort name)) tuple

/-- Parameter restriction commutes with taking the type of a tuple in an
elementary extension. -/
@[simp]
theorem parameterRestriction_typeOfElementaryExtension
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : N.Assignment domain) :
    parameterRestriction (domain := domain) map M parameter
        (typeOfElementaryExtension (parameter := parameter)
          embedding tuple) =
      typeOfElementaryExtension
        (parameter := fun sort name ↦ parameter sort (map sort name))
        embedding tuple := by
  apply Subtype.ext
  exact CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile
    map N (fun sort name ↦ embedding sort (parameter sort name)) tuple

/-- The two marginal types of a joint type in the doubled context. -/
def pairRestriction
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    CompleteTypeSpace M parameter (Context.double domain) →
      CompleteTypeSpace M parameter domain ×
        CompleteTypeSpace M parameter domain :=
  fun type ↦
    (variableRestriction Context.leftDoubleRenaming M parameter type,
      variableRestriction Context.rightDoubleRenaming M parameter type)

/-- Taking both marginals of a joint type is continuous. -/
theorem continuous_pairRestriction
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Continuous (pairRestriction (domain := domain) M parameter) :=
  (continuous_variableRestriction Context.leftDoubleRenaming M parameter).prodMk
    (continuous_variableRestriction Context.rightDoubleRenaming M parameter)

@[simp]
theorem pairRestriction_realizedType_doubleAssignment
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (left right : M.Assignment domain) :
    pairRestriction (domain := domain) M parameter
        (realizedType M parameter
          (Context.doubleAssignment M domain left right)) =
      (realizedType M parameter left, realizedType M parameter right) := by
  have hleft :
      (fun i ↦ (Context.leftDoubleRenaming (.ofIndex i)).lookup
        (Context.doubleAssignment M domain left right)) = left := by
    funext i
    exact Context.leftDoubleRenaming_lookup_doubleAssignment
      M domain left right (.ofIndex i)
  have hright :
      (fun i ↦ (Context.rightDoubleRenaming (.ofIndex i)).lookup
        (Context.doubleAssignment M domain left right)) = right := by
    funext i
    exact Context.rightDoubleRenaming_lookup_doubleAssignment
      M domain left right (.ofIndex i)
  unfold pairRestriction
  rw [variableRestriction_realizedType,
    variableRestriction_realizedType, hleft, hright]

/-- The two marginals of a joint elementary-extension tuple are the types of
its two tuple blocks. -/
@[simp]
theorem pairRestriction_typeOfElementaryExtension_doubleAssignment
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (left right : N.Assignment domain) :
    pairRestriction (domain := domain) M parameter
        (typeOfElementaryExtension (parameter := parameter) embedding
          (Context.doubleAssignment N domain left right)) =
      (typeOfElementaryExtension (parameter := parameter) embedding left,
        typeOfElementaryExtension (parameter := parameter) embedding right) := by
  have hleft :
      (fun i ↦ (Context.leftDoubleRenaming (.ofIndex i)).lookup
        (Context.doubleAssignment N domain left right)) = left := by
    funext i
    exact Context.leftDoubleRenaming_lookup_doubleAssignment
      N domain left right (.ofIndex i)
  have hright :
      (fun i ↦ (Context.rightDoubleRenaming (.ofIndex i)).lookup
        (Context.doubleAssignment N domain left right)) = right := by
    funext i
    exact Context.rightDoubleRenaming_lookup_doubleAssignment
      N domain left right (.ofIndex i)
  unfold pairRestriction
  rw [variableRestriction_typeOfElementaryExtension,
    variableRestriction_typeOfElementaryExtension, hleft, hright]

/-- Marginals of an arbitrary joint elementary-extension tuple are obtained
by pulling the tuple back along the two block inclusions. -/
@[simp]
theorem pairRestriction_typeOfElementaryExtension
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : N.Assignment (Context.double domain)) :
    pairRestriction (domain := domain) M parameter
        (typeOfElementaryExtension (parameter := parameter) embedding tuple) =
      (typeOfElementaryExtension (parameter := parameter) embedding
          (fun i ↦ (Context.leftDoubleRenaming (.ofIndex i)).lookup tuple),
        typeOfElementaryExtension (parameter := parameter) embedding
          (fun i ↦ (Context.rightDoubleRenaming (.ofIndex i)).lookup tuple)) := by
  unfold pairRestriction
  rw [variableRestriction_typeOfElementaryExtension,
    variableRestriction_typeOfElementaryExtension]

/-- Every pair of complete types has a joint extension in the doubled
context.  This is compact amalgamation at the profile level. -/
theorem pairRestriction_surjective
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Function.Surjective (pairRestriction (domain := domain) M parameter) := by
  let restriction := pairRestriction (domain := domain) M parameter
  let realizedPair : M.Assignment domain × M.Assignment domain →
      CompleteTypeSpace M parameter domain ×
        CompleteTypeSpace M parameter domain :=
    fun pair ↦
      (realizedType M parameter pair.1, realizedType M parameter pair.2)
  have hdense : DenseRange realizedPair := by
    exact (denseRange_realizedType (domain := domain) M parameter).prodMap
      (denseRange_realizedType (domain := domain) M parameter)
  have hclosed : IsClosed (Set.range restriction) :=
    (isCompact_range
      (continuous_pairRestriction (domain := domain) M parameter)).isClosed
  have hrealized : Set.range realizedPair ⊆ Set.range restriction := by
    rintro _ ⟨⟨left, right⟩, rfl⟩
    exact ⟨realizedType M parameter
        (Context.doubleAssignment M domain left right),
      pairRestriction_realizedType_doubleAssignment
        M parameter left right⟩
  intro pair
  have hpair : pair ∈ closure (Set.range realizedPair) := by
    rw [hdense.closure_eq]
    exact Set.mem_univ pair
  have : pair ∈ closure (Set.range restriction) :=
    closure_mono hrealized hpair
  rw [hclosed.closure_eq] at this
  exact this

/-- The normalized metric formula comparing one pair of corresponding
coordinates in the doubled context. -/
def pairDistanceFormula (i : Fin arity) :
    ParameterizedFormula L Parameters (Context.double domain) where
  formulaArity := arity + (Context.sorts domain).length
  formulaDomain := Context.double domain
  source := fun j ↦ .variable (.ofIndex j)
  formula := .distance
    (.variable (Context.leftDoubleRenaming (.ofIndex i)))
    (.variable (Context.rightDoubleRenaming (.ofIndex i)))

/-- Compare an object tuple with the tuple coordinates adjoined as the right
summand of the parameter family. -/
def anchoredDistanceFormula (i : Fin arity) :
    ParameterizedFormula L (ExtendedParameters Parameters domain) domain where
  formulaArity := 2
  formulaDomain := fun _ ↦ domain i
  source := fun j ↦ Fin.cases
    (.parameter (.inr (.ofIndex i)))
    (fun _ ↦ .variable (.ofIndex i)) j
  formula := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))

/-- The raw tuple distance recorded by a joint complete profile. -/
def jointDistance
    (type : CompleteTypeSpace M parameter (Context.double domain)) : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    L.metricBound (domain i) *
      TruthValue.toNNReal (type.1 (pairDistanceFormula i))

/-- On a realized joint type, the profile cost is the ordinary sup tuple
distance between its two blocks. -/
@[simp]
theorem jointDistance_realizedType_doubleAssignment
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (left right : M.Assignment domain) :
    jointDistance (domain := domain)
        (realizedType M parameter
          (Context.doubleAssignment M domain left right)) =
      tupleNNDist M.Carrier left right := by
  unfold jointDistance tupleNNDist
  apply Finset.sup_congr rfl
  intro i hi
  rw [realizedType_apply]
  unfold ParameterizedFormula.value
  have hassignment :
      (pairDistanceFormula i).assignment M parameter
          (Context.doubleAssignment M domain left right) =
        Context.doubleAssignment M domain left right := by
    funext j
    rfl
  rw [hassignment]
  dsimp [pairDistanceFormula]
  simp only [Term.realize_variable]
  change L.metricBound (domain i) *
      TruthValue.toNNReal (normalizedDistance M (domain i)
        ((Context.leftDoubleRenaming (.ofIndex i)).lookup
          (Context.doubleAssignment M domain left right))
        ((Context.rightDoubleRenaming (.ofIndex i)).lookup
          (Context.doubleAssignment M domain left right))) =
    nndist (left i) (right i)
  rw [Context.leftDoubleRenaming_lookup_doubleAssignment,
    Context.rightDoubleRenaming_lookup_doubleAssignment]
  apply NNReal.eq
  simp only [NNReal.coe_mul, TruthValue.coe_toNNReal,
    normalizedDistance_coe, NNReal.coe_div]
  exact mul_div_cancel₀ ((nndist (left i) (right i) : ℝ≥0) : ℝ)
    (NNReal.coe_ne_zero.mpr (L.metricBound_ne_zero (domain i)))

/-- The same cost computation for a pair realized in any common elementary
extension. -/
@[simp]
theorem jointDistance_typeOfElementaryExtension_doubleAssignment
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (left right : N.Assignment domain) :
    jointDistance (domain := domain)
        (typeOfElementaryExtension (parameter := parameter) embedding
          (Context.doubleAssignment N domain left right)) =
      tupleNNDist N.Carrier left right := by
  unfold jointDistance tupleNNDist
  apply Finset.sup_congr rfl
  intro i hi
  rw [typeOfElementaryExtension_apply]
  unfold ParameterizedFormula.value
  have hassignment :
      (pairDistanceFormula i).assignment N
          (fun sort name ↦ embedding sort (parameter sort name))
          (Context.doubleAssignment N domain left right) =
        Context.doubleAssignment N domain left right := by
    funext j
    rfl
  rw [hassignment]
  dsimp [pairDistanceFormula]
  simp only [Term.realize_variable]
  change L.metricBound (domain i) *
      TruthValue.toNNReal (normalizedDistance N (domain i)
        ((Context.leftDoubleRenaming (.ofIndex i)).lookup
          (Context.doubleAssignment N domain left right))
        ((Context.rightDoubleRenaming (.ofIndex i)).lookup
          (Context.doubleAssignment N domain left right))) =
    nndist (left i) (right i)
  rw [Context.leftDoubleRenaming_lookup_doubleAssignment,
    Context.rightDoubleRenaming_lookup_doubleAssignment]
  apply NNReal.eq
  simp only [NNReal.coe_mul, TruthValue.coe_toNNReal,
    normalizedDistance_coe, NNReal.coe_div]
  exact mul_div_cancel₀ ((nndist (left i) (right i) : ℝ≥0) : ℝ)
    (NNReal.coe_ne_zero.mpr (L.metricBound_ne_zero (domain i)))

/-- The cost of an arbitrary joint tuple is the sup distance between its two
pulled-back blocks. -/
@[simp]
theorem jointDistance_typeOfElementaryExtension
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : N.Assignment (Context.double domain)) :
    jointDistance (domain := domain)
        (typeOfElementaryExtension (parameter := parameter) embedding tuple) =
      tupleNNDist N.Carrier
        (fun i ↦ (Context.leftDoubleRenaming (.ofIndex i)).lookup tuple)
        (fun i ↦ (Context.rightDoubleRenaming (.ofIndex i)).lookup tuple) := by
  unfold jointDistance tupleNNDist
  apply Finset.sup_congr rfl
  intro i hi
  rw [typeOfElementaryExtension_apply]
  unfold ParameterizedFormula.value
  have hassignment :
      (pairDistanceFormula i).assignment N
          (fun sort name ↦ embedding sort (parameter sort name)) tuple =
        tuple := by
    funext j
    rfl
  rw [hassignment]
  dsimp [pairDistanceFormula]
  simp only [Term.realize_variable]
  apply NNReal.eq
  simp only [NNReal.coe_mul, TruthValue.coe_toNNReal,
    normalizedDistance_coe, NNReal.coe_div]
  exact mul_div_cancel₀
    ((nndist
      ((Context.leftDoubleRenaming (.ofIndex i)).lookup tuple)
      ((Context.rightDoubleRenaming (.ofIndex i)).lookup tuple) : ℝ≥0) : ℝ)
    (NNReal.coe_ne_zero.mpr (L.metricBound_ne_zero (domain i)))

/-- The joint-profile distance coordinate is continuous in the logic
topology. -/
theorem continuous_jointDistance
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) :
    Continuous (jointDistance (domain := domain) (M := M)
      (parameter := parameter)) := by
  unfold jointDistance
  apply continuous_induced_rng.2
  generalize (Finset.univ : Finset (Fin arity)) = coordinates
  induction coordinates using Finset.induction_on with
  | empty =>
      simpa using (continuous_const :
        Continuous (fun _ : CompleteTypeSpace M parameter
          (Context.double domain) ↦ (0 : ℝ)))
  | @insert i coordinates hi induction =>
      have hcoordinate : Continuous (fun type :
          CompleteTypeSpace M parameter (Context.double domain) ↦
          ((L.metricBound (domain i) *
            TruthValue.toNNReal (type.1 (pairDistanceFormula i)) : ℝ≥0) : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp
            (TruthValue.continuous_toNNReal.comp
              (continuous_evaluation (M := M) (parameter := parameter)
                (pairDistanceFormula i))))
      simpa only [Finset.sup_insert, NNReal.coe_max] using
        hcoordinate.max induction

/-- Joint complete profiles whose left and right marginals are prescribed
types. -/
abbrev JointExtension
    (first second : CompleteTypeSpace M parameter domain) : Type _ :=
  { joint : CompleteTypeSpace M parameter (Context.double domain) //
    pairRestriction (domain := domain) M parameter joint = (first, second) }

namespace JointExtension

variable (first second : CompleteTypeSpace M parameter domain)

/-- The joint-extension fiber is compact. -/
instance compactSpace : CompactSpace (JointExtension first second) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq
    (continuous_pairRestriction (domain := domain) M parameter)
    continuous_const).isCompact

/-- The joint-extension fiber is nonempty. -/
instance nonempty : Nonempty (JointExtension first second) := by
  obtain ⟨joint, hjoint⟩ :=
    pairRestriction_surjective (domain := domain) M parameter (first, second)
  exact ⟨⟨joint, hjoint⟩⟩

/-- The cost of one joint extension. -/
def cost (joint : JointExtension first second) : ℝ≥0 :=
  jointDistance (domain := domain) joint.1

/-- Joint-extension cost is continuous. -/
theorem continuous_cost : Continuous (cost first second) :=
  (continuous_jointDistance (domain := domain) M parameter).comp
    continuous_subtype_val

/-- The left block of the canonical ultrapower realization of a joint type.
-/
def ultrapowerLeft (joint : JointExtension first second) :
    (ReducedProduct.completedReducedProduct
      (realizingUltrafilter joint.1) (fun _ ↦ M)).toPrestructure.Assignment
        domain :=
  fun i ↦ (Context.leftDoubleRenaming (.ofIndex i)).lookup
    (ultrapowerTuple joint.1)

/-- The right block of the canonical ultrapower realization of a joint type.
-/
def ultrapowerRight (joint : JointExtension first second) :
    (ReducedProduct.completedReducedProduct
      (realizingUltrafilter joint.1) (fun _ ↦ M)).toPrestructure.Assignment
        domain :=
  fun i ↦ (Context.rightDoubleRenaming (.ofIndex i)).lookup
    (ultrapowerTuple joint.1)

/-- The canonical ultrapower left block realizes the prescribed first
marginal. -/
theorem typeOf_ultrapowerLeft (joint : JointExtension first second) :
    typeOfElementaryExtension (parameter := parameter)
        (ultrapowerElementaryEmbedding joint.1) (ultrapowerLeft first second joint) =
      first := by
  have hfull :
      typeOfElementaryExtension (parameter := parameter)
          (ultrapowerElementaryEmbedding joint.1) (ultrapowerTuple joint.1) =
        joint.1 := by
    apply Subtype.ext
    exact realizedCompleteTypeProfile_ultrapowerTuple joint.1
  have hmargins := congrArg
    (pairRestriction (domain := domain) M parameter) hfull
  rw [pairRestriction_typeOfElementaryExtension] at hmargins
  exact (congrArg Prod.fst hmargins).trans (congrArg Prod.fst joint.property)

/-- The canonical ultrapower right block realizes the prescribed second
marginal. -/
theorem typeOf_ultrapowerRight (joint : JointExtension first second) :
    typeOfElementaryExtension (parameter := parameter)
        (ultrapowerElementaryEmbedding joint.1) (ultrapowerRight first second joint) =
      second := by
  have hfull :
      typeOfElementaryExtension (parameter := parameter)
          (ultrapowerElementaryEmbedding joint.1) (ultrapowerTuple joint.1) =
        joint.1 := by
    apply Subtype.ext
    exact realizedCompleteTypeProfile_ultrapowerTuple joint.1
  have hmargins := congrArg
    (pairRestriction (domain := domain) M parameter) hfull
  rw [pairRestriction_typeOfElementaryExtension] at hmargins
  exact (congrArg Prod.snd hmargins).trans (congrArg Prod.snd joint.property)

/-- The cost of a joint type is the actual distance between the two blocks
in its canonical common ultrapower realization. -/
theorem cost_eq_tupleNNDist_ultrapower (joint : JointExtension first second) :
    cost first second joint =
      tupleNNDist
        (ReducedProduct.completedReducedProduct
          (realizingUltrafilter joint.1) (fun _ ↦ M)).Carrier
        (ultrapowerLeft first second joint)
        (ultrapowerRight first second joint) := by
  have hfull :
      typeOfElementaryExtension (parameter := parameter)
          (ultrapowerElementaryEmbedding joint.1) (ultrapowerTuple joint.1) =
        joint.1 := by
    apply Subtype.ext
    exact realizedCompleteTypeProfile_ultrapowerTuple joint.1
  change jointDistance (domain := domain) joint.1 = _
  calc
    jointDistance (domain := domain) joint.1 =
        jointDistance (domain := domain)
          (typeOfElementaryExtension (parameter := parameter)
            (ultrapowerElementaryEmbedding joint.1)
            (ultrapowerTuple joint.1)) :=
      congrArg (jointDistance (domain := domain)) hfull.symm
    _ = _ := jointDistance_typeOfElementaryExtension
      (ultrapowerElementaryEmbedding joint.1) (ultrapowerTuple joint.1)

end JointExtension

/-- The intrinsic distance between two complete types, represented without
a chosen monster model as the infimum of the compact joint-extension fiber.
-/
def intrinsicNNDist
    (first second : CompleteTypeSpace M parameter domain) : ℝ≥0 :=
  sInf (Set.range (JointExtension.cost first second))

/-- The intrinsic distance is attained by a joint complete type. -/
theorem exists_jointExtension_cost_eq_intrinsicNNDist
    (first second : CompleteTypeSpace M parameter domain) :
    ∃ joint : JointExtension first second,
      JointExtension.cost first second joint =
        intrinsicNNDist first second := by
  have hcompact : IsCompact
      (Set.range (JointExtension.cost first second)) :=
    isCompact_range (JointExtension.continuous_cost first second)
  have hmem : intrinsicNNDist first second ∈
      Set.range (JointExtension.cost first second) := by
    exact hcompact.sInf_mem (Set.range_nonempty _)
  rcases hmem with ⟨joint, hjoint⟩
  exact ⟨joint, hjoint⟩

/-- Every joint extension bounds the intrinsic distance from above. -/
theorem intrinsicNNDist_le_cost
    (first second : CompleteTypeSpace M parameter domain)
    (joint : JointExtension first second) :
    intrinsicNNDist first second ≤ JointExtension.cost first second joint := by
  exact csInf_le (by simp) ⟨joint, rfl⟩

/-- Every pair of realizations in a common elementary extension gives an
upper bound on the intrinsic distance. -/
theorem intrinsicNNDist_le_tupleNNDist_of_commonRealization
    (first second : CompleteTypeSpace M parameter domain)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (left right : N.Assignment domain)
    (hleft : typeOfElementaryExtension (parameter := parameter)
      embedding left = first)
    (hright : typeOfElementaryExtension (parameter := parameter)
      embedding right = second) :
    intrinsicNNDist first second ≤ tupleNNDist N.Carrier left right := by
  let joint : JointExtension first second :=
    ⟨typeOfElementaryExtension (parameter := parameter) embedding
        (Context.doubleAssignment N domain left right), by
      simp only [pairRestriction_typeOfElementaryExtension_doubleAssignment,
        hleft, hright]⟩
  calc
    intrinsicNNDist first second ≤
        JointExtension.cost first second joint :=
      intrinsicNNDist_le_cost first second joint
    _ = tupleNNDist N.Carrier left right := by
      exact jointDistance_typeOfElementaryExtension_doubleAssignment
        embedding left right

/-- The infimum is realized as an actual tuple distance in the canonical
common ultrapower of a minimizing joint type. -/
theorem exists_minimizing_commonRealization
    (first second : CompleteTypeSpace M parameter domain) :
    ∃ joint : JointExtension first second,
      JointExtension.cost first second joint = intrinsicNNDist first second ∧
      typeOfElementaryExtension (parameter := parameter)
          (ultrapowerElementaryEmbedding joint.1)
          (JointExtension.ultrapowerLeft first second joint) = first ∧
      typeOfElementaryExtension (parameter := parameter)
          (ultrapowerElementaryEmbedding joint.1)
          (JointExtension.ultrapowerRight first second joint) = second ∧
      tupleNNDist
          (ReducedProduct.completedReducedProduct
            (realizingUltrafilter joint.1) (fun _ ↦ M)).Carrier
          (JointExtension.ultrapowerLeft first second joint)
          (JointExtension.ultrapowerRight first second joint) =
        intrinsicNNDist first second := by
  obtain ⟨joint, hjoint⟩ :=
    exists_jointExtension_cost_eq_intrinsicNNDist first second
  refine ⟨joint, hjoint,
    JointExtension.typeOf_ultrapowerLeft first second joint,
    JointExtension.typeOf_ultrapowerRight first second joint, ?_⟩
  rw [← JointExtension.cost_eq_tupleNNDist_ultrapower first second joint]
  exact hjoint

/-- Restricting object-variable coordinates is contractive for the intrinsic
type metrics. -/
theorem intrinsicNNDist_variableRestriction_le
    (map : Context.Renaming domain otherDomain)
    (first second : CompleteTypeSpace M parameter otherDomain) :
    intrinsicNNDist
        (variableRestriction map M parameter first)
        (variableRestriction map M parameter second) ≤
      intrinsicNNDist first second := by
  obtain ⟨joint, _, hfirst, hsecond, hdistance⟩ :=
    exists_minimizing_commonRealization first second
  let N := ReducedProduct.completedReducedProduct
    (realizingUltrafilter joint.1) (fun _ ↦ M)
  let embedding : ElementaryEmbedding M N.toPrestructure :=
    ultrapowerElementaryEmbedding joint.1
  let left : N.toPrestructure.Assignment otherDomain :=
    JointExtension.ultrapowerLeft first second joint
  let right : N.toPrestructure.Assignment otherDomain :=
    JointExtension.ultrapowerRight first second joint
  have hleft : typeOfElementaryExtension (parameter := parameter)
      embedding (map.pullAssignment left) =
        variableRestriction map M parameter first := by
    calc
      typeOfElementaryExtension (parameter := parameter)
          embedding (map.pullAssignment left) =
        variableRestriction map M parameter
          (typeOfElementaryExtension (parameter := parameter)
            embedding left) :=
        (variableRestriction_typeOfElementaryExtension
          map embedding left).symm
      _ = variableRestriction map M parameter first :=
        congrArg (variableRestriction map M parameter) hfirst
  have hright : typeOfElementaryExtension (parameter := parameter)
      embedding (map.pullAssignment right) =
        variableRestriction map M parameter second := by
    calc
      typeOfElementaryExtension (parameter := parameter)
          embedding (map.pullAssignment right) =
        variableRestriction map M parameter
          (typeOfElementaryExtension (parameter := parameter)
            embedding right) :=
        (variableRestriction_typeOfElementaryExtension
          map embedding right).symm
      _ = variableRestriction map M parameter second :=
        congrArg (variableRestriction map M parameter) hsecond
  calc
    intrinsicNNDist
        (variableRestriction map M parameter first)
        (variableRestriction map M parameter second) ≤
      tupleNNDist N.Carrier
        (map.pullAssignment left) (map.pullAssignment right) :=
      intrinsicNNDist_le_tupleNNDist_of_commonRealization
        _ _ embedding _ _ hleft hright
    _ ≤ tupleNNDist N.Carrier left right :=
      tupleNNDist_pullAssignment_le N.Carrier map left right
    _ = intrinsicNNDist first second := hdistance

/-- Restricting the named parameter set is contractive for the intrinsic
type metrics.  This is BBHU Proposition 8.11(3). -/
theorem intrinsicNNDist_parameterRestriction_le
    {SmallParameters : L.SortType → Type q}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (first second : CompleteTypeSpace M parameter domain) :
    intrinsicNNDist
        (parameterRestriction (domain := domain) map M parameter first)
        (parameterRestriction (domain := domain) map M parameter second) ≤
      intrinsicNNDist first second := by
  obtain ⟨joint, _, hfirst, hsecond, hdistance⟩ :=
    exists_minimizing_commonRealization first second
  let N := ReducedProduct.completedReducedProduct
    (realizingUltrafilter joint.1) (fun _ ↦ M)
  let embedding : ElementaryEmbedding M N.toPrestructure :=
    ultrapowerElementaryEmbedding joint.1
  let left : N.toPrestructure.Assignment domain :=
    JointExtension.ultrapowerLeft first second joint
  let right : N.toPrestructure.Assignment domain :=
    JointExtension.ultrapowerRight first second joint
  let smallParameter :
      ∀ sort, SmallParameters sort → M.Carrier sort :=
    fun sort name ↦ parameter sort (map sort name)
  have hleft : typeOfElementaryExtension (parameter := smallParameter)
      embedding left =
        parameterRestriction (domain := domain) map M parameter first := by
    calc
      typeOfElementaryExtension (parameter := smallParameter)
          embedding left =
        parameterRestriction (domain := domain) map M parameter
          (typeOfElementaryExtension (parameter := parameter)
            embedding left) :=
        (parameterRestriction_typeOfElementaryExtension
          map embedding left).symm
      _ = parameterRestriction (domain := domain) map M parameter first :=
        congrArg (parameterRestriction (domain := domain) map M parameter)
          hfirst
  have hright : typeOfElementaryExtension (parameter := smallParameter)
      embedding right =
        parameterRestriction (domain := domain) map M parameter second := by
    calc
      typeOfElementaryExtension (parameter := smallParameter)
          embedding right =
        parameterRestriction (domain := domain) map M parameter
          (typeOfElementaryExtension (parameter := parameter)
            embedding right) :=
        (parameterRestriction_typeOfElementaryExtension
          map embedding right).symm
      _ = parameterRestriction (domain := domain) map M parameter second :=
        congrArg (parameterRestriction (domain := domain) map M parameter)
          hsecond
  calc
    intrinsicNNDist
        (parameterRestriction (domain := domain) map M parameter first)
        (parameterRestriction (domain := domain) map M parameter second) ≤
      tupleNNDist N.Carrier left right :=
      intrinsicNNDist_le_tupleNNDist_of_commonRealization
        _ _ embedding left right hleft hright
    _ = intrinsicNNDist first second := hdistance

/-- The intrinsic distance satisfies the triangle inequality.  Two minimizing
common realizations are amalgamated by passing the first ambient structure to
a saturated elementary extension, adjoining the middle tuple as named
parameters, and transferring the second right-hand tuple while preserving its
complete type over those names. -/
theorem intrinsicNNDist_triangle
    (first middle last : CompleteTypeSpace M parameter domain) :
    intrinsicNNDist first last ≤
      intrinsicNNDist first middle + intrinsicNNDist middle last := by
  obtain ⟨jointFM, _, hfirst, hmiddleFM, hdistanceFM⟩ :=
    exists_minimizing_commonRealization first middle
  obtain ⟨jointML, _, hmiddleML, hlast, hdistanceML⟩ :=
    exists_minimizing_commonRealization middle last
  let NFM := ReducedProduct.completedReducedProduct
    (realizingUltrafilter jointFM.1) (fun _ ↦ M)
  let NML := ReducedProduct.completedReducedProduct
    (realizingUltrafilter jointML.1) (fun _ ↦ M)
  let embeddingFM : ElementaryEmbedding M NFM.toPrestructure :=
    ultrapowerElementaryEmbedding jointFM.1
  let embeddingML : ElementaryEmbedding M NML.toPrestructure :=
    ultrapowerElementaryEmbedding jointML.1
  let firstTuple : NFM.Assignment domain :=
    JointExtension.ultrapowerLeft first middle jointFM
  let middleFMTuple : NFM.Assignment domain :=
    JointExtension.ultrapowerRight first middle jointFM
  let middleMLTuple : NML.Assignment domain :=
    JointExtension.ultrapowerLeft middle last jointML
  let lastTuple : NML.Assignment domain :=
    JointExtension.ultrapowerRight middle last jointML
  let LiftedParameters : L.SortType → Type (max u v w x z) :=
    fun sort ↦ ULift.{max u v w x z}
      (ExtendedParameters Parameters domain sort)
  let nameCardinal : Cardinal.{max u v w x z} :=
    #(Σ sort, LiftedParameters sort)
  let saturationCardinal : Cardinal.{max u v w x z} :=
    Order.succ (max ℵ₀ nameCardinal)
  have hsaturationInfinite : ℵ₀ ≤ saturationCardinal := by
    exact (le_max_left ℵ₀ nameCardinal).trans (Order.le_succ _)
  let extension := saturatedElementaryExtension NFM saturationCardinal
    hsaturationInfinite
  let embeddingTarget : ElementaryEmbedding M extension.target.toPrestructure :=
    extension.embedding.comp embeddingFM
  let firstTargetTuple : extension.target.Assignment domain :=
    extension.embedding.toEmbedding.mapAssignment firstTuple
  let middleTargetTuple : extension.target.Assignment domain :=
    extension.embedding.toEmbedding.mapAssignment middleFMTuple
  let sourceParameter : ∀ sort, Parameters sort → NML.Carrier sort :=
    fun sort name ↦ embeddingML sort (parameter sort name)
  let targetParameter : ∀ sort, Parameters sort → extension.target.Carrier sort :=
    fun sort name ↦ embeddingTarget sort (parameter sort name)
  have hmiddleTarget :
      typeOfElementaryExtension (parameter := parameter)
          embeddingTarget middleTargetTuple = middle := by
    exact (typeOfElementaryExtension_comp_mapAssignment (parameter := parameter)
      embeddingFM extension.embedding middleFMTuple).trans hmiddleFM
  have hmiddleSame : ParameterizedTuplesHaveSameType
      NML.toPrestructure extension.target.toPrestructure
      sourceParameter targetParameter
      middleMLTuple middleTargetTuple := by
    rw [← realizedCompleteTypeProfile_eq_iff]
    exact (congrArg Subtype.val hmiddleML).trans
      (congrArg Subtype.val hmiddleTarget).symm
  have hparameterSame : ParameterInterpretationsHaveSameType
      NML.toPrestructure extension.target.toPrestructure
      (extendParameterInterpretation sourceParameter middleMLTuple)
      (extendParameterInterpretation targetParameter middleTargetTuple) :=
    hmiddleSame.extendParameters
  let sourceLifted : ∀ sort, LiftedParameters sort → NML.Carrier sort :=
    fun sort name ↦
      extendParameterInterpretation sourceParameter middleMLTuple sort name.down
  let targetLifted : ∀ sort, LiftedParameters sort →
      extension.target.Carrier sort :=
    fun sort name ↦
      extendParameterInterpretation targetParameter middleTargetTuple sort name.down
  have hparameterLifted : ParameterInterpretationsHaveSameType
      NML.toPrestructure extension.target.toPrestructure
      sourceLifted targetLifted := by
    exact hparameterSame.reindex
      (fun sort (name : LiftedParameters sort) ↦ name.down)
  have hnameCardinal : nameCardinal < saturationCardinal := by
    exact (le_max_right ℵ₀ nameCardinal).trans_lt (Order.lt_succ _)
  obtain ⟨lastTargetTuple, hlastSame⟩ :=
    extension.isSaturated.exists_parameterizedTuple_sameType_of_parameterSameType
      sourceLifted targetLifted hnameCardinal hparameterLifted lastTuple
  let oldParameterName : ∀ sort, Parameters sort → LiftedParameters sort :=
    fun _ name ↦ ULift.up (.inl name)
  have hlastProfiles :
      realizedCompleteTypeProfile NML.toPrestructure sourceParameter lastTuple =
        realizedCompleteTypeProfile extension.target.toPrestructure targetParameter
          lastTargetTuple := by
    funext formula
    have hvalue := hlastSame.formulaValue_eq
      (formula.reindexParameters oldParameterName)
    change (formula.reindexParameters oldParameterName).value
        NML.toPrestructure sourceLifted lastTuple =
      (formula.reindexParameters oldParameterName).value
        extension.target.toPrestructure targetLifted lastTargetTuple at hvalue
    simpa only [ParameterizedFormula.value_reindexParameters,
      sourceLifted, targetLifted, oldParameterName,
      extendParameterInterpretation, ULift.down_up] using hvalue
  have hlastTarget :
      typeOfElementaryExtension (parameter := parameter)
          embeddingTarget lastTargetTuple = last := by
    apply Subtype.ext
    exact hlastProfiles.symm.trans (congrArg Subtype.val hlast)
  have hcoordinateDistance (i : Fin arity) :
      nndist (middleMLTuple i) (lastTuple i) =
        nndist (middleTargetTuple i) (lastTargetTuple i) := by
    let formula :=
      (anchoredDistanceFormula (Parameters := Parameters) (domain := domain) i)
        |>.reindexParameters (fun sort name ↦
          (ULift.up name : LiftedParameters sort))
    have hvalue := hlastSame.formulaValue_eq formula
    apply (normalizedDistance_eq_iff_nndist_eq
      NML.toPrestructure extension.target.toPrestructure (domain i)
      (middleMLTuple i) (lastTuple i)
      (middleTargetTuple i) (lastTargetTuple i)).mp
    simpa only [formula, anchoredDistanceFormula,
      ParameterizedFormula.value_reindexParameters,
      ParameterizedFormula.value, ParameterizedFormula.assignment,
      sourceLifted, targetLifted, extendParameterInterpretation,
      ULift.down_up, Formula.realize, Term.realize,
      Context.Variable.lookup, Fin.cases_zero, Fin.cases_succ] using hvalue
  have hdistanceMLTarget : tupleNNDist extension.target.Carrier
      middleTargetTuple lastTargetTuple = intrinsicNNDist middle last := by
    calc
      tupleNNDist extension.target.Carrier
          middleTargetTuple lastTargetTuple =
        tupleNNDist NML.Carrier middleMLTuple lastTuple := by
          unfold tupleNNDist
          apply Finset.sup_congr rfl
          intro i hi
          exact (hcoordinateDistance i).symm
      _ = intrinsicNNDist middle last := hdistanceML
  have hfirstTarget :
      typeOfElementaryExtension (parameter := parameter)
          embeddingTarget firstTargetTuple = first := by
    exact (typeOfElementaryExtension_comp_mapAssignment (parameter := parameter)
      embeddingFM extension.embedding firstTuple).trans hfirst
  have hdistanceFMTarget : tupleNNDist extension.target.Carrier
      firstTargetTuple middleTargetTuple = intrinsicNNDist first middle := by
    calc
      tupleNNDist extension.target.Carrier
          firstTargetTuple middleTargetTuple =
        tupleNNDist NFM.Carrier firstTuple middleFMTuple :=
          extension.embedding.toEmbedding.tupleNNDist_mapAssignment
            firstTuple middleFMTuple
      _ = intrinsicNNDist first middle := hdistanceFM
  calc
    intrinsicNNDist first last ≤
        tupleNNDist extension.target.Carrier
          firstTargetTuple lastTargetTuple :=
      intrinsicNNDist_le_tupleNNDist_of_commonRealization
        first last embeddingTarget firstTargetTuple lastTargetTuple
        hfirstTarget hlastTarget
    _ ≤ tupleNNDist extension.target.Carrier
          firstTargetTuple middleTargetTuple +
        tupleNNDist extension.target.Carrier
          middleTargetTuple lastTargetTuple :=
      tupleNNDist_triangle extension.target.Carrier
        firstTargetTuple middleTargetTuple lastTargetTuple
    _ = intrinsicNNDist first middle + intrinsicNNDist middle last := by
      rw [hdistanceFMTarget, hdistanceMLTarget]

/-- A type has intrinsic distance zero from itself. -/
@[simp]
theorem intrinsicNNDist_self
    (type : CompleteTypeSpace M parameter domain) :
    intrinsicNNDist type type = 0 := by
  have htype :
      typeOfElementaryExtension (parameter := parameter)
          (ultrapowerElementaryEmbedding type) (ultrapowerTuple type) = type := by
    apply Subtype.ext
    exact realizedCompleteTypeProfile_ultrapowerTuple type
  apply le_antisymm
  · exact (intrinsicNNDist_le_tupleNNDist_of_commonRealization
      type type (ultrapowerElementaryEmbedding type)
      (ultrapowerTuple type) (ultrapowerTuple type) htype htype).trans_eq
        (tupleNNDist_self _ _)
  · exact bot_le

/-- Intrinsic distance is symmetric. -/
theorem intrinsicNNDist_comm
    (first second : CompleteTypeSpace M parameter domain) :
    intrinsicNNDist first second = intrinsicNNDist second first := by
  apply le_antisymm
  · obtain ⟨joint, _, hsecond, hfirst, hdistance⟩ :=
      exists_minimizing_commonRealization second first
    have hbound := intrinsicNNDist_le_tupleNNDist_of_commonRealization
      first second (ultrapowerElementaryEmbedding joint.1)
      (JointExtension.ultrapowerRight second first joint)
      (JointExtension.ultrapowerLeft second first joint) hfirst hsecond
    rw [tupleNNDist_comm] at hbound
    exact hbound.trans_eq hdistance
  · obtain ⟨joint, _, hfirst, hsecond, hdistance⟩ :=
      exists_minimizing_commonRealization first second
    have hbound := intrinsicNNDist_le_tupleNNDist_of_commonRealization
      second first (ultrapowerElementaryEmbedding joint.1)
      (JointExtension.ultrapowerRight first second joint)
      (JointExtension.ultrapowerLeft first second joint) hsecond hfirst
    rw [tupleNNDist_comm] at hbound
    exact hbound.trans_eq hdistance

/-- Zero intrinsic distance separates complete types. -/
theorem eq_of_intrinsicNNDist_eq_zero
    {first second : CompleteTypeSpace M parameter domain}
    (hzero : intrinsicNNDist first second = 0) : first = second := by
  obtain ⟨joint, _, hfirst, hsecond, hdistance⟩ :=
    exists_minimizing_commonRealization first second
  let U := ReducedProduct.completedReducedProduct
    (realizingUltrafilter joint.1) (fun _ ↦ M)
  have htupleZero : tupleNNDist U.Carrier
      (JointExtension.ultrapowerLeft first second joint)
      (JointExtension.ultrapowerRight first second joint) = 0 :=
    hdistance.trans hzero
  have htuples :
      JointExtension.ultrapowerLeft first second joint =
        JointExtension.ultrapowerRight first second joint := by
    exact U.assignment_eq_of_tupleNNDist_eq_zero htupleZero
  calc
    first = typeOfElementaryExtension (parameter := parameter)
        (ultrapowerElementaryEmbedding joint.1)
        (JointExtension.ultrapowerLeft first second joint) := hfirst.symm
    _ = typeOfElementaryExtension (parameter := parameter)
        (ultrapowerElementaryEmbedding joint.1)
        (JointExtension.ultrapowerRight first second joint) := by rw [htuples]
    _ = second := hsecond

/-- Every formula-evaluation coordinate retains its syntactic uniform
continuity control for the intrinsic type distance.  This is the quantitative
core of BBHU Proposition 8.7. -/
theorem nndist_evaluation_le
    (formula : ParameterizedFormula L Parameters domain)
    (first second : CompleteTypeSpace M parameter domain) :
    nndist (evaluation formula first) (evaluation formula second) ≤
      formula.formula.modulus (intrinsicNNDist first second) := by
  obtain ⟨joint, _, hfirst, hsecond, hdistance⟩ :=
    exists_minimizing_commonRealization first second
  let U := ReducedProduct.completedReducedProduct
    (realizingUltrafilter joint.1) (fun _ ↦ M)
  let embedding := ultrapowerElementaryEmbedding joint.1
  let left := JointExtension.ultrapowerLeft first second joint
  let right := JointExtension.ultrapowerRight first second joint
  have hfirstValue : evaluation formula first =
      formula.value U.toPrestructure
        (fun sort name ↦ embedding sort (parameter sort name)) left := by
    change evaluation formula first = evaluation formula
      (typeOfElementaryExtension (parameter := parameter)
        (ultrapowerElementaryEmbedding joint.1)
        (JointExtension.ultrapowerLeft first second joint))
    exact (congrArg (evaluation formula) hfirst).symm
  have hsecondValue : evaluation formula second =
      formula.value U.toPrestructure
        (fun sort name ↦ embedding sort (parameter sort name)) right := by
    change evaluation formula second = evaluation formula
      (typeOfElementaryExtension (parameter := parameter)
        (ultrapowerElementaryEmbedding joint.1)
        (JointExtension.ultrapowerRight first second joint))
    exact (congrArg (evaluation formula) hsecond).symm
  rw [hfirstValue, hsecondValue]
  exact (formula.nndist_value_le U.toPrestructure
    (fun sort name ↦ embedding sort (parameter sort name)) left right).trans_eq
      (congrArg formula.formula.modulus hdistance)

end CompleteTypeSpace

end


end ContinuousLogic
