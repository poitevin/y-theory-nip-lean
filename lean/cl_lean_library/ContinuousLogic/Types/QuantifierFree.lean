import ContinuousLogic.Types.Theory

/-!
# Quantifier-free type spaces

Quantifier-free profiles use the same parameterized-formula syntax and logic
topology as complete profiles, with coordinates restricted by the existing
syntactic `Formula.IsQuantifierFree` predicate.  For an arbitrary theory, the
qf type space is the compact image of `TheoryTypeSpace` under this coordinate
restriction.  Thus it is not a parallel semantic foundation: every qf type
has a full-type lift by construction, and the image agrees with the closure
of realized qf profiles because realized full types are dense.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

universe u v w x z

/-- A parameterized formula together with a proof that its underlying
formula is quantifier-free. -/
abbrev QuantifierFreeParameterizedFormula
    (L : Signature.{u, v, w}) (Parameters : L.SortType → Type z)
    {arity : ℕ} (domain : Context L arity) :=
  { formula : ParameterizedFormula L Parameters domain //
    formula.formula.IsQuantifierFree }

/-- A truth-value profile on all quantifier-free parameterized formulas. -/
abbrev QuantifierFreeTypeProfile
    (L : Signature.{u, v, w}) (Parameters : L.SortType → Type z)
    {arity : ℕ} (domain : Context L arity) :=
  QuantifierFreeParameterizedFormula L Parameters domain → TruthValue

namespace QuantifierFreeParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}

/-- Reindex the object variables of a quantifier-free parameterized formula.
-/
def reindexVariables
    (formula : QuantifierFreeParameterizedFormula L Parameters domain)
    (map : Context.Renaming domain otherDomain) :
    QuantifierFreeParameterizedFormula L Parameters otherDomain :=
  ⟨formula.1.reindexVariables map, formula.2⟩

end QuantifierFreeParameterizedFormula

namespace CompleteTypeProfile

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Forget the quantified-formula coordinates of a complete profile. -/
def quantifierFreeRestriction
    (profile : CompleteTypeProfile L Parameters domain) :
    QuantifierFreeTypeProfile L Parameters domain :=
  fun formula ↦ profile formula.1

/-- Coordinate restriction from complete to quantifier-free profiles is
continuous. -/
theorem continuous_quantifierFreeRestriction :
    Continuous (quantifierFreeRestriction :
      CompleteTypeProfile L Parameters domain →
        QuantifierFreeTypeProfile L Parameters domain) := by
  apply continuous_pi
  intro formula
  exact continuous_apply formula.1

end CompleteTypeProfile

namespace QuantifierFreeTypeProfile

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}

/-- Restrict a qf profile along a typed variable renaming. -/
def restrictVariables (map : Context.Renaming domain otherDomain) :
    QuantifierFreeTypeProfile L Parameters otherDomain →
      QuantifierFreeTypeProfile L Parameters domain :=
  fun profile formula ↦ profile (formula.reindexVariables map)

/-- Qf profile variable restriction is continuous in the pointwise topology.
-/
theorem continuous_restrictVariables
    (map : Context.Renaming domain otherDomain) :
    Continuous (restrictVariables map :
      QuantifierFreeTypeProfile L Parameters otherDomain →
        QuantifierFreeTypeProfile L Parameters domain) := by
  apply continuous_pi
  intro formula
  exact continuous_apply (formula.reindexVariables map)

/-- Restricting variables commutes with forgetting quantified coordinates.
-/
@[simp]
theorem restrictVariables_quantifierFreeRestriction
    (map : Context.Renaming domain otherDomain)
    (profile : CompleteTypeProfile L Parameters otherDomain) :
    restrictVariables map (CompleteTypeProfile.quantifierFreeRestriction profile) =
      CompleteTypeProfile.quantifierFreeRestriction
        (CompleteTypeProfile.restrictVariables map profile) :=
  rfl

end QuantifierFreeTypeProfile

/-- The quantifier-free type space of an arbitrary theory is the image of
its full type space under restriction to qf formula coordinates. -/
def QuantifierFreeTheoryTypeSpace
    {L : Signature.{u, v, w}} (theory : Theory L)
    {arity : ℕ} (domain : Context L arity) :=
  Set.range (fun type : TheoryTypeSpace.{u, v, w, x} theory domain ↦
    CompleteTypeProfile.quantifierFreeRestriction type.1)

namespace QuantifierFreeTheoryTypeSpace

variable {L : Signature.{u, v, w}} {theory : Theory L}
  {arity otherArity : ℕ} {domain : Context L arity}
  {otherDomain : Context L otherArity}

/-- The map forgetting quantified coordinates. -/
def ofFullType (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain :=
  ⟨CompleteTypeProfile.quantifierFreeRestriction type.1, ⟨type, rfl⟩⟩

/-- Forgetting quantified coordinates is continuous. -/
theorem continuous_ofFullType :
    Continuous (ofFullType :
      TheoryTypeSpace.{u, v, w, x} theory domain →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) := by
  apply continuous_induced_rng.2
  exact CompleteTypeProfile.continuous_quantifierFreeRestriction.comp
    continuous_subtype_val

/-- Every qf theory type has a full-type lift. -/
theorem ofFullType_surjective :
    Function.Surjective (ofFullType :
      TheoryTypeSpace.{u, v, w, x} theory domain →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) := by
  rintro ⟨profile, ⟨type, htype⟩⟩
  refine ⟨type, ?_⟩
  apply Subtype.ext
  exact htype

/-- Qf theory type spaces are compact as continuous images of the full
compact theory type spaces. -/
instance compactSpace :
    CompactSpace
      (QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_range
    (CompleteTypeProfile.continuous_quantifierFreeRestriction.comp
      continuous_subtype_val)

/-- Qf theory type spaces are Hausdorff. -/
instance t2Space :
    T2Space (QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :=
  inferInstance

/-- A tuple in a model of the theory determines its qf type. -/
def realizedType
    (realization : TheoryRealization.{u, v, w, x} theory domain) :
    QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain :=
  ofFullType (TheoryTypeSpace.realizedType realization)

/-- Realized qf types are dense.  This follows from density of realized full
types and continuity and surjectivity of the forgetful map. -/
theorem denseRange_realizedType :
    DenseRange (realizedType :
      TheoryRealization.{u, v, w, x} theory domain →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) := by
  exact (ofFullType_surjective
    (theory := theory) (domain := domain)).denseRange.comp
      (TheoryTypeSpace.denseRange_realizedType
        (theory := theory) (domain := domain))
      (continuous_ofFullType
        (theory := theory) (domain := domain))

/-- Evaluation at one quantifier-free formula coordinate. -/
def evaluation
    (formula : QuantifierFreeParameterizedFormula L
      (ParameterFreeNames L) domain)
    (type : QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :
    TruthValue :=
  type.1 formula

/-- Qf formula coordinates are continuous. -/
theorem continuous_evaluation
    (formula : QuantifierFreeParameterizedFormula L
      (ParameterFreeNames L) domain) :
    Continuous (evaluation (theory := theory) formula) :=
  (continuous_apply formula).comp continuous_subtype_val

/-- Restrict a qf theory type along a typed variable renaming. -/
def variableRestriction (map : Context.Renaming domain otherDomain) :
    QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory otherDomain →
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain := by
  intro type
  refine ⟨QuantifierFreeTypeProfile.restrictVariables map type.1, ?_⟩
  obtain ⟨fullType, hfullType⟩ := type.2
  refine ⟨TheoryTypeSpace.variableRestriction map fullType, ?_⟩
  change CompleteTypeProfile.quantifierFreeRestriction
      (CompleteTypeProfile.restrictVariables map fullType.1) =
    QuantifierFreeTypeProfile.restrictVariables map type.1
  rw [← QuantifierFreeTypeProfile.restrictVariables_quantifierFreeRestriction]
  exact congrArg (QuantifierFreeTypeProfile.restrictVariables map) hfullType

/-- Qf variable restriction is continuous. -/
theorem continuous_variableRestriction
    (map : Context.Renaming domain otherDomain) :
    Continuous (variableRestriction (theory := theory) map :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory otherDomain →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) := by
  apply continuous_induced_rng.2
  exact (QuantifierFreeTypeProfile.continuous_restrictVariables map).comp
    continuous_subtype_val

/-- The qf restriction square with full theory types commutes. -/
@[simp]
theorem variableRestriction_ofFullType
    (map : Context.Renaming domain otherDomain)
    (type : TheoryTypeSpace.{u, v, w, x} theory otherDomain) :
    variableRestriction map (ofFullType type) =
      ofFullType (TheoryTypeSpace.variableRestriction map type) := by
  apply Subtype.ext
  rfl

/-- Qf variable restriction is surjective whenever assignments extend along
the renaming in every model of the theory. -/
theorem variableRestriction_surjective_of_hasAssignmentExtension
    (map : Context.Renaming domain otherDomain)
    (hmap : ∀ (M : Prestructure.{u, v, w, x} L),
      Theory.Models theory M → map.HasAssignmentExtension M.Carrier) :
    Function.Surjective
      (variableRestriction (theory := theory) map :
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory otherDomain →
          QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) := by
  intro target
  obtain ⟨fullTarget, hfullTarget⟩ :=
    (ofFullType_surjective
      (theory := theory) (domain := domain)) target
  obtain ⟨fullSource, hfullSource⟩ :=
    (TheoryTypeSpace.variableRestriction_surjective_of_hasAssignmentExtension
      map hmap) fullTarget
  refine ⟨ofFullType fullSource, ?_⟩
  rw [variableRestriction_ofFullType, hfullSource, hfullTarget]

/-- Project a qf type on a context with a finite prepended block to its suffix
coordinates. -/
def suffixVariableRestriction
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory
        (Context.prepend (Context.sorts prefixDomain) suffixDomain) →
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory suffixDomain :=
  variableRestriction
    (fun var ↦ var.prependSuffix (Context.sorts prefixDomain))

/-- Split-context qf restriction is continuous. -/
theorem continuous_suffixVariableRestriction
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    Continuous (suffixVariableRestriction (theory := theory)
      prefixDomain suffixDomain) :=
  continuous_variableRestriction
    (fun var ↦ var.prependSuffix (Context.sorts prefixDomain))

/-- Every qf type on a suffix context extends after finitely many object
variables are prepended. -/
theorem suffixVariableRestriction_surjective
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    Function.Surjective
      (suffixVariableRestriction (theory := theory)
        prefixDomain suffixDomain :
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory
            (Context.prepend (Context.sorts prefixDomain) suffixDomain) →
          QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory suffixDomain) := by
  apply variableRestriction_surjective_of_hasAssignmentExtension
  intro M hM
  exact Context.Renaming.prependSuffix_hasAssignmentExtension
    M prefixDomain suffixDomain

end QuantifierFreeTheoryTypeSpace

end

end ContinuousLogic
