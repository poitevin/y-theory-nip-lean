import ContinuousLogic.Types.CountableSupport
import ContinuousLogic.Elementary.StrongHomogeneity
import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Automorphisms, definable closure, and algebraic orbits

This file develops the parameter-fixing automorphism API and proves the BBHU
fixed-point characterization of definable closure over a small base in a
saturated strongly homogeneous structure.  It also shows that the orbit of
an algebraic point is contained in a single compact definable set.
-/

namespace ContinuousLogic

noncomputable section

open Set Cardinal

universe u v w x y z

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Isomorphisms preserve parameterized formula values when they carry the
source parameter interpretation to the target interpretation. -/
theorem value_isomorphism
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (isomorphism : Isomorphism M N)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hparameter : ∀ sort name,
      isomorphism sort (source sort name) = target sort name)
    (formula : ParameterizedFormula L Parameters domain)
    (tuple : M.Assignment domain) :
    formula.value M source tuple =
      formula.value N target
        (isomorphism.toEmbedding.mapAssignment tuple) := by
  let embedding := ElementaryEmbedding.ofIsomorphism isomorphism
  have hparameterFunction :
      (fun sort name ↦ isomorphism sort (source sort name)) = target := by
    funext sort name
    exact hparameter sort name
  have hassignment : isomorphism.toEmbedding.mapAssignment
      (formula.assignment M source tuple) =
        formula.assignment N target
          (isomorphism.toEmbedding.mapAssignment tuple) := by
    funext i
    change isomorphism (formula.formulaDomain i)
        ((formula.source i).value M source tuple) =
      (formula.source i).value N target
        (isomorphism.toEmbedding.mapAssignment tuple)
    calc
      isomorphism (formula.formulaDomain i)
          ((formula.source i).value M source tuple) =
        (formula.source i).value N
          (fun sort name ↦ isomorphism sort (source sort name))
          (isomorphism.toEmbedding.mapAssignment tuple) := by
            simpa only [embedding, ElementaryEmbedding.ofIsomorphism,
              Embedding.mapAssignment] using
                (formula.source i).map_value embedding source tuple
      _ = (formula.source i).value N target
          (isomorphism.toEmbedding.mapAssignment tuple) := by
        rw [hparameterFunction]
  unfold value
  rw [embedding.map_formula]
  exact congrArg (formula.formula.realize N) hassignment

end ParameterizedFormula

namespace Isomorphism

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, x} L}

/-- An automorphism fixes a many-sorted subset pointwise. -/
def Fixes (automorphism : Isomorphism M M)
    (A : ∀ sort, Set (M.Carrier sort)) : Prop :=
  ∀ sort value, value ∈ A sort → automorphism sort value = value

theorem fixes_parameter
    (automorphism : Isomorphism M M)
    {A : ∀ sort, Set (M.Carrier sort)}
    (hfixes : automorphism.Fixes A) (sort : L.SortType)
    (name : A sort) : automorphism sort name.1 = name.1 :=
  hfixes sort name.1 name.2

end Isomorphism

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L}
  {kappa : Cardinal.{max u v w x}}
  {Parameters : L.SortType → Type (max u v w x)}
  {arity : ℕ} {domain : Context L arity}

/-- Saturation realizes every complete type over a parameter family smaller
than the saturation cardinal inside the structure itself. -/
theorem realizedType_surjective_of_isSaturated
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (hparameters : #(Σ sort, Parameters sort) < kappa) :
    Function.Surjective
      (CompleteTypeSpace.realizedType M.toPrestructure parameter :
        M.toPrestructure.Assignment domain →
          CompleteTypeSpace M.toPrestructure parameter domain) := by
  intro type
  let N := ReducedProduct.completedReducedProduct
    (realizingUltrafilter type) (fun _ ↦ M.toPrestructure)
  let embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure :=
    ultrapowerElementaryEmbedding type
  let source : ∀ sort, Parameters sort → N.Carrier sort :=
    fun sort name ↦ embedding sort (parameter sort name)
  have hsameBase : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure parameter source := by
    intro formulaArity formulaDomain formula names
    simpa only [source, Embedding.mapAssignment] using
      embedding.map_formula formula
        (fun i ↦ parameter (formulaDomain i) (names i))
  obtain ⟨tuple, htuple⟩ :=
    hsaturated.exists_parameterizedTuple_sameType_of_parameterSameType
      source parameter hparameters hsameBase.symm (ultrapowerTuple type)
  refine ⟨tuple, ?_⟩
  apply Subtype.ext
  have hsourceProfile : realizedCompleteTypeProfile N.toPrestructure source
      (ultrapowerTuple type) = type.1 := by
    simpa only [source, embedding, ultrapowerElementaryEmbedding,
      ultrapowerParameter] using
        realizedCompleteTypeProfile_ultrapowerTuple type
  calc
    (realizedType M.toPrestructure parameter tuple).1 =
        realizedCompleteTypeProfile N.toPrestructure source
          (ultrapowerTuple type) := by
      funext formula
      exact (htuple.formulaValue_eq formula).symm
    _ = type.1 := hsourceProfile

end CompleteTypeSpace

/-- Universe-lifted names for the elements of a many-sorted subset. -/
abbrev LiftedSubsetNames
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :=
  ULift.{max u v w x} (A sort)

/-- Interpret a lifted subset name by its underlying element. -/
def liftedSubsetParameter
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) :
    ∀ sort, LiftedSubsetNames M A sort → M.Carrier sort :=
  fun _ name ↦ name.down.1

/-- Names for a small base together with one distinguished point coordinate.
-/
abbrev AugmentedSubsetNames
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :=
  ExtendedParameters (LiftedSubsetNames M A) (Context.singleton sort)

/-- Adding a finite typed tuple to an infinite-cardinal-small parameter family
preserves smallness. -/
theorem extendedParameters_small
    {L : Signature.{u, v, w}}
    {Parameters : L.SortType → Type (max u v w x)}
    {arity : ℕ} (domain : Context L arity)
    {kappa : Cardinal.{max u v w x}}
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (hsmall : #(Σ sort, Parameters sort) < kappa) :
    #(Σ sort, ExtendedParameters Parameters domain sort) < kappa := by
  unfold ExtendedParameters
  rw [← hasCardinalLT_iff_cardinal_mk_lt]
  rw [hasCardinalLT_iff_of_equiv
      (Equiv.sigmaSumDistrib Parameters (Context.Variable domain)) kappa,
    hasCardinalLT_sum_iff _ _ kappa hinfinite]
  refine ⟨(hasCardinalLT_iff_cardinal_mk_lt _ kappa).2 hsmall, ?_⟩
  exact (hasCardinalLT_iff_of_equiv
    (Context.sigmaVariableEquiv domain) kappa).2
      (hasCardinalLT_of_finite (Fin arity) kappa hinfinite)

/-- Adding one distinguished point name preserves smallness over every
infinite controlling cardinal. -/
theorem augmentedSubsetNames_small
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    {kappa : Cardinal.{max u v w x}}
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    #(Σ parameterSort,
      AugmentedSubsetNames M A sort parameterSort) < kappa := by
  exact extendedParameters_small (Context.singleton sort) hinfinite hsmall

/-- Saturation and strong homogeneity turn pointwise automorphism invariance
over a small base into definability over that base. -/
theorem mem_definableClosure_of_fixed_by_automorphisms
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      AugmentedSubsetNames M A sort parameterSort) < kappa)
    (hfixed : ∀ automorphism :
        Isomorphism M.toPrestructure M.toPrestructure,
      automorphism.Fixes A → automorphism sort point = point) :
    point ∈ definableClosure M A sort := by
  let domain := Context.singleton sort
  let liftedParameter := liftedSubsetParameter M A
  let pointTuple : M.toPrestructure.Assignment domain :=
    M.toPrestructure.singletonAssignment sort point
  let augmentedParameter : ∀ parameterSort,
      AugmentedSubsetNames M A sort parameterSort →
        M.Carrier parameterSort :=
    extendParameterInterpretation liftedParameter pointTuple
  let inclusion : ∀ parameterSort, LiftedSubsetNames M A parameterSort →
      AugmentedSubsetNames M A sort parameterSort :=
    fun _ name ↦ Sum.inl name
  let restriction :
      C(CompleteTypeSpace M.toPrestructure augmentedParameter domain,
        CompleteTypeSpace M.toPrestructure liftedParameter domain) :=
    ⟨CompleteTypeSpace.parameterRestriction
        (domain := domain) inclusion M.toPrestructure augmentedParameter,
      CompleteTypeSpace.continuous_parameterRestriction
        (domain := domain) inclusion M.toPrestructure augmentedParameter⟩
  let pointName : AugmentedSubsetNames M A sort sort :=
    Sum.inr (Context.Variable.ofIndex 0)
  let distanceFormula : ParameterizedFormula L
      (AugmentedSubsetNames M A sort) domain :=
    ParameterizedFormula.pointDistanceParameter pointName
  let distanceEvaluation :
      C(CompleteTypeSpace M.toPrestructure augmentedParameter domain,
        TruthValue) :=
    CompleteTypeSpace.formulaEvaluation distanceFormula
  have hquotient : Topology.IsQuotientMap restriction :=
    IsQuotientMap.of_surjective_continuous
      (CompleteTypeSpace.parameterRestriction_surjective
        (domain := domain) inclusion M.toPrestructure augmentedParameter)
      restriction.continuous
  have hfactors : Function.FactorsThrough distanceEvaluation restriction := by
    intro first second hrestriction
    obtain ⟨firstTuple, hfirstTuple⟩ :=
      CompleteTypeSpace.realizedType_surjective_of_isSaturated
        (domain := domain) hsaturated augmentedParameter hsmall first
    obtain ⟨secondTuple, hsecondTuple⟩ :=
      CompleteTypeSpace.realizedType_surjective_of_isSaturated
        (domain := domain) hsaturated augmentedParameter hsmall second
    have hfirstRestriction : restriction first =
        CompleteTypeSpace.realizedType M.toPrestructure liftedParameter
          firstTuple := by
      rw [← hfirstTuple]
      change CompleteTypeSpace.parameterRestriction inclusion M.toPrestructure
          augmentedParameter
          (CompleteTypeSpace.realizedType M.toPrestructure
            augmentedParameter firstTuple) = _
      simpa only [augmentedParameter, liftedParameter,
        extendParameterInterpretation] using
          (CompleteTypeSpace.parameterRestriction_realizedType
            (domain := domain) inclusion M.toPrestructure
              augmentedParameter firstTuple)
    have hsecondRestriction : restriction second =
        CompleteTypeSpace.realizedType M.toPrestructure liftedParameter
          secondTuple := by
      rw [← hsecondTuple]
      change CompleteTypeSpace.parameterRestriction inclusion M.toPrestructure
          augmentedParameter
          (CompleteTypeSpace.realizedType M.toPrestructure
            augmentedParameter secondTuple) = _
      simpa only [augmentedParameter, liftedParameter,
        extendParameterInterpretation] using
          (CompleteTypeSpace.parameterRestriction_realizedType
            (domain := domain) inclusion M.toPrestructure
              augmentedParameter secondTuple)
    have hsmallType : CompleteTypeSpace.realizedType M.toPrestructure
        liftedParameter firstTuple =
      CompleteTypeSpace.realizedType M.toPrestructure
        liftedParameter secondTuple :=
      hfirstRestriction.symm.trans
        (hrestriction.trans hsecondRestriction)
    have hsameTuple : ParameterizedTuplesHaveSameType
        M.toPrestructure M.toPrestructure liftedParameter liftedParameter
          firstTuple secondTuple :=
      realizedCompleteTypeProfile_eq_iff.mp
        (congrArg Subtype.val hsmallType)
    obtain ⟨automorphism, hautomorphism⟩ :=
      hhomogeneous (AugmentedSubsetNames M A sort) hsmall
        (extendParameterInterpretation liftedParameter firstTuple)
        (extendParameterInterpretation liftedParameter secondTuple)
        hsameTuple.extendParameters
    have hfixes : automorphism.Fixes A := by
      intro parameterSort value hvalue
      let name : LiftedSubsetNames M A parameterSort :=
        ULift.up ⟨value, hvalue⟩
      simpa only [name, LiftedSubsetNames, liftedParameter,
        liftedSubsetParameter, extendParameterInterpretation, ULift.down_up]
        using hautomorphism parameterSort (Sum.inl name)
    have hpointFixed : automorphism sort point = point :=
      hfixed automorphism hfixes
    have htupleMapped : automorphism sort (firstTuple 0) = secondTuple 0 := by
      simpa only [extendParameterInterpretation, domain,
        Prestructure.singletonAssignment, pointTuple]
        using hautomorphism sort
          (Sum.inr (Context.Variable.ofIndex 0))
    have hnormalized : normalizedDistance M.toPrestructure sort
        (firstTuple 0) point =
      normalizedDistance M.toPrestructure sort (secondTuple 0) point := by
      apply (normalizedDistance_eq_iff_nndist_eq
        M.toPrestructure M.toPrestructure sort
          (firstTuple 0) point (secondTuple 0) point).mpr
      have hisometry :=
        (automorphism.toEmbedding.isometry sort).nndist_eq
          (firstTuple 0) point
      rw [htupleMapped, hpointFixed] at hisometry
      exact hisometry.symm
    rw [← hfirstTuple, ← hsecondTuple]
    simpa only [distanceEvaluation, distanceFormula,
      CompleteTypeSpace.formulaEvaluation_apply,
      CompleteTypeSpace.realizedType_apply,
      ParameterizedFormula.value_pointDistanceParameter,
      augmentedParameter, pointName, extendParameterInterpretation,
      pointTuple, Prestructure.singletonAssignment] using hnormalized
  let descended :
      C(CompleteTypeSpace M.toPrestructure liftedParameter domain,
        TruthValue) :=
    Topology.IsQuotientMap.lift (f := restriction)
      hquotient distanceEvaluation hfactors
  let typePredicate :=
    CompleteTypeSpace.definablePredicateOfContinuous descended
  let liftedPredicate := typePredicate.toStructure
  let predicate : StructureDefinablePredicate L (fun parameterSort ↦
      A parameterSort) domain M.toPrestructure (fun _ name ↦ name.1) :=
    StructureDefinablePredicate.reindexParameters
      (SmallParameters := LiftedSubsetNames M A)
      (LargeParameters := fun parameterSort ↦ A parameterSort)
      (parameter := fun _ name ↦ name.1)
      (fun _ (name : LiftedSubsetNames M A _) ↦ name.down) liftedPredicate
  refine ⟨predicate, ?_⟩
  funext tuple
  let augmentedType := CompleteTypeSpace.realizedType M.toPrestructure
    augmentedParameter tuple
  have hlift := congrArg
    (fun function : C(CompleteTypeSpace M.toPrestructure
        augmentedParameter domain, TruthValue) ↦ function augmentedType)
    (hquotient.lift_comp distanceEvaluation hfactors)
  simp only [ContinuousMap.comp_apply] at hlift
  have hrestrictionAugmented : restriction augmentedType =
      CompleteTypeSpace.realizedType M.toPrestructure liftedParameter tuple := by
    change CompleteTypeSpace.parameterRestriction inclusion M.toPrestructure
        augmentedParameter
        (CompleteTypeSpace.realizedType M.toPrestructure
          augmentedParameter tuple) = _
    simpa only [augmentedParameter, liftedParameter,
      extendParameterInterpretation] using
        (CompleteTypeSpace.parameterRestriction_realizedType
          (domain := domain) inclusion M.toPrestructure
            augmentedParameter tuple)
  change descended (restriction augmentedType) =
    distanceEvaluation augmentedType at hlift
  rw [hrestrictionAugmented] at hlift
  simpa only [predicate, liftedPredicate, typePredicate,
    CompleteTypeSpace.DefinablePredicate.toStructure_apply,
    StructureDefinablePredicate.reindexParameters_toFun,
    pointDistancePredicate, distanceEvaluation, distanceFormula,
    CompleteTypeSpace.formulaEvaluation_apply, augmentedType,
    CompleteTypeSpace.realizedType_apply,
    ParameterizedFormula.value_pointDistanceParameter,
    augmentedParameter, pointName, extendParameterInterpretation,
    pointTuple, domain, Prestructure.singletonAssignment] using hlift

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- A definable predicate is invariant under every automorphism fixing its
named parameter interpretation. -/
theorem apply_mapAssignment_eq_of_isomorphism
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (automorphism : Isomorphism M M)
    (hparameter : ∀ sort name,
      automorphism sort (parameter sort name) = parameter sort name)
    (tuple : M.Assignment domain) :
    predicate (automorphism.toEmbedding.mapAssignment tuple) =
      predicate tuple := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨formula, hformula⟩ :=
    predicate.exists_formula_uniformly_close (half_pos hε)
  have hinvariant := formula.value_isomorphism automorphism
    parameter parameter hparameter tuple
  calc
    dist (predicate (automorphism.toEmbedding.mapAssignment tuple))
        (predicate tuple) ≤
      dist (predicate (automorphism.toEmbedding.mapAssignment tuple))
          (formula.value M parameter
            (automorphism.toEmbedding.mapAssignment tuple)) +
        dist (formula.value M parameter
          (automorphism.toEmbedding.mapAssignment tuple)) (predicate tuple) :=
      dist_triangle _ _ _
    _ = dist (predicate (automorphism.toEmbedding.mapAssignment tuple))
          (formula.value M parameter
            (automorphism.toEmbedding.mapAssignment tuple)) +
        dist (formula.value M parameter tuple) (predicate tuple) := by
      rw [hinvariant]
    _ ≤ ε := by
      have hleft := hformula
        (automorphism.toEmbedding.mapAssignment tuple)
      have hright := hformula tuple
      rw [dist_comm] at hleft
      linarith

end StructureDefinablePredicate

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, x} L}
  {A : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}
  {predicate : M.Assignment domain → TruthValue}

/-- Every predicate definable over `A` is invariant under automorphisms
fixing `A` pointwise. -/
theorem apply_mapAssignment_eq_of_fixes
    (hpredicate : IsDefinablePredicateOver M A domain predicate)
    (automorphism : Isomorphism M M) (hfixes : automorphism.Fixes A)
    (tuple : M.Assignment domain) :
    predicate (automorphism.toEmbedding.mapAssignment tuple) =
      predicate tuple := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  rw [← hdefinable]
  exact definable.apply_mapAssignment_eq_of_isomorphism automorphism
    (automorphism.fixes_parameter (A := A) hfixes) tuple

end IsDefinablePredicateOver

/-- Every element definable over `A` is fixed by every automorphism fixing
`A` pointwise. -/
theorem Isomorphism.fixed_of_mem_definableClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    (automorphism : Isomorphism M.toPrestructure M.toPrestructure)
    (hfixes : automorphism.Fixes A) {point : M.Carrier sort}
    (hpoint : point ∈ definableClosure M A sort) :
    automorphism sort point = point := by
  apply (pointDistancePredicate_eq_trueValue_iff M sort point
    (automorphism sort point)).mp
  have hinvariant :=
    IsDefinablePredicateOver.apply_mapAssignment_eq_of_fixes hpoint
      automorphism hfixes (M.toPrestructure.singletonAssignment sort point)
  change normalizedDistance M.toPrestructure sort
      (automorphism sort point) point =
    normalizedDistance M.toPrestructure sort point point at hinvariant
  exact hinvariant.trans (by
    apply Subtype.ext
    simp only [normalizedDistance_coe, nndist_self, zero_div, NNReal.coe_zero,
      trueValue_coe])

/-- The points fixed by every automorphism fixing `A` pointwise. -/
def automorphismFixedPoints
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    Set (M.Carrier sort) :=
  {point | ∀ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
    automorphism.Fixes A → automorphism sort point = point}

theorem mem_automorphismFixedPoints_iff
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    {point : M.Carrier sort} :
    point ∈ automorphismFixedPoints M A sort ↔
      ∀ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
        automorphism.Fixes A → automorphism sort point = point :=
  Iff.rfl

/-- Definable closure is always contained in the pointwise fixed set over
the same parameters. -/
theorem definableClosure_subset_automorphismFixedPoints
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    definableClosure M A sort ⊆ automorphismFixedPoints M A sort := by
  intro point hpoint automorphism hfixes
  exact automorphism.fixed_of_mem_definableClosure hfixes hpoint

/-- In a saturated strongly homogeneous structure, pointwise fixed points
over a small base belong to definable closure. -/
theorem automorphismFixedPoints_subset_definableClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    automorphismFixedPoints M A sort ⊆ definableClosure M A sort := by
  intro point hpoint
  exact mem_definableClosure_of_fixed_by_automorphisms hsaturated
    hhomogeneous A sort point
      (augmentedSubsetNames_small M A sort hinfinite hsmall) hpoint

/-- Over a small base in a saturated strongly homogeneous structure,
definable closure is exactly the pointwise fixed set of the base
automorphism group. -/
theorem definableClosure_eq_automorphismFixedPoints
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    definableClosure M A sort = automorphismFixedPoints M A sort :=
  Set.Subset.antisymm
    (definableClosure_subset_automorphismFixedPoints M A sort)
    (automorphismFixedPoints_subset_definableClosure hsaturated
      hhomogeneous hinfinite A sort hsmall)

namespace UniversalDomain

/-- The fixed-point characterization specialized to an explicit universal
domain package. -/
theorem definableClosure_eq_automorphismFixedPoints
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w x}}
    (U : UniversalDomain.{u, v, w, x} L theory kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (U.model.Carrier sort)) (sort : L.SortType)
    (hsmall : U.Small (LiftedSubsetNames U.model A)) :
    definableClosure U.model A sort =
      automorphismFixedPoints U.model A sort :=
  ContinuousLogic.definableClosure_eq_automorphismFixedPoints U.saturated
    U.stronglyHomogeneous hinfinite A sort hsmall

end UniversalDomain

/-- The orbit of a point under automorphisms fixing `A` pointwise. -/
def automorphismOrbit
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort) : Set (M.Carrier sort) :=
  {image | ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
    automorphism.Fixes A ∧ automorphism sort point = image}

theorem mem_automorphismOrbit_iff
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    {point image : M.Carrier sort} :
    image ∈ automorphismOrbit M A sort point ↔
      ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
        automorphism.Fixes A ∧ automorphism sort point = image :=
  Iff.rfl

/-- A closed definable set is preserved by every automorphism fixing its
parameters pointwise. -/
theorem Isomorphism.mem_image_of_isDefinableSetOver
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    (automorphism : Isomorphism M.toPrestructure M.toPrestructure)
    (hfixes : automorphism.Fixes A) {set : Set (M.Carrier sort)}
    (hset : IsDefinableSetOver M A set) (hclosed : IsClosed set)
    {point : M.Carrier sort} (hpoint : point ∈ set) :
    automorphism sort point ∈ set := by
  have hnonempty : set.Nonempty := ⟨point, hpoint⟩
  rw [← (normalizedSetDistance_eq_trueValue_iff_mem
    M.toPrestructure sort hnonempty hclosed (automorphism sort point))]
  have hinvariant :=
    IsDefinablePredicateOver.apply_mapAssignment_eq_of_fixes hset
      automorphism hfixes (M.toPrestructure.singletonAssignment sort point)
  have hzero := (normalizedSetDistance_eq_trueValue_iff_mem
    M.toPrestructure sort hnonempty hclosed point).2 hpoint
  simpa only [Prestructure.singletonAssignment, Embedding.mapAssignment]
    using hinvariant.trans hzero

/-- Every automorphic image over `A` of a point in `acl(A)` lies in the same
compact `A`-definable witness set. -/
theorem Isomorphism.mem_compact_definableSet_of_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    (automorphism : Isomorphism M.toPrestructure M.toPrestructure)
    (hfixes : automorphism.Fixes A) {point : M.Carrier sort}
    (hpoint : point ∈ algebraicClosure M A sort) :
    ∃ set : Set (M.Carrier sort), IsCompact set ∧ point ∈ set ∧
      automorphism sort point ∈ set ∧ IsDefinableSetOver M A set := by
  obtain ⟨set, hcompact, hmem, hdefinable⟩ := hpoint
  letI : T0Space (M.Carrier sort) :=
    ⟨fun {_ _} h ↦ M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (M.Carrier sort) :=
    MetricSpace.ofT0PseudoMetricSpace (M.Carrier sort)
  refine ⟨set, hcompact, hmem, ?_, hdefinable⟩
  exact automorphism.mem_image_of_isDefinableSetOver hfixes hdefinable
    hcompact.isClosed hmem

/-- The full automorphism orbit over `A` of an algebraic point is contained
in one compact `A`-definable set. -/
theorem exists_compact_definableSet_automorphismOrbit_subset
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    {point : M.Carrier sort}
    (hpoint : point ∈ algebraicClosure M A sort) :
    ∃ set : Set (M.Carrier sort), IsCompact set ∧ point ∈ set ∧
      automorphismOrbit M A sort point ⊆ set ∧
      IsDefinableSetOver M A set := by
  obtain ⟨set, hcompact, hmem, hdefinable⟩ := hpoint
  letI : T0Space (M.Carrier sort) :=
    ⟨fun {_ _} h ↦ M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (M.Carrier sort) :=
    MetricSpace.ofT0PseudoMetricSpace (M.Carrier sort)
  refine ⟨set, hcompact, hmem, ?_, hdefinable⟩
  rintro image ⟨automorphism, hfixes, rfl⟩
  exact automorphism.mem_image_of_isDefinableSetOver hfixes hdefinable
    hcompact.isClosed hmem

end
end ContinuousLogic
