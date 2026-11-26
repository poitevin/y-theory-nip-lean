import ContinuousLogic.Types.DefinableAutomorphism

/-!
# Type realizations and automorphism orbits

This file proves the finite-tuple form of the small-base same-type iff
automorphism theorem and its compactness consequence for algebraic points.
-/

namespace ContinuousLogic

noncomputable section

open Set Cardinal

universe u v w x z

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}}
  {Parameters : L.SortType → Type z}
  {M : Prestructure.{u, v, w, x} L}
  {arity : ℕ} {domain : Context L arity}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- The realized-type map from the metric assignment space to the compact
logic type space is continuous. -/
theorem continuous_realizedType :
    Continuous (realizedType M parameter :
      M.Assignment domain → CompleteTypeSpace M parameter domain) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro formula
  exact (StructureDefinablePredicate.ofFormula
    (M := M) (parameter := parameter) formula).uniformContinuous.continuous

end CompleteTypeSpace

/-- Two finite tuples have the same complete type over a many-sorted base. -/
def TuplesHaveSameTypeOver
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (first second : M.Assignment domain) : Prop :=
  CompleteTypeSpace.realizedType M.toPrestructure
      (liftedSubsetParameter M A) first =
    CompleteTypeSpace.realizedType M.toPrestructure
      (liftedSubsetParameter M A) second

theorem tuplesHaveSameTypeOver_iff
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)}
    {arity : ℕ} {domain : Context L arity}
    {first second : M.Assignment domain} :
    TuplesHaveSameTypeOver M A domain first second ↔
      ParameterizedTuplesHaveSameType M.toPrestructure M.toPrestructure
        (liftedSubsetParameter M A) (liftedSubsetParameter M A)
          first second := by
  constructor
  · intro h
    exact realizedCompleteTypeProfile_eq_iff.mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact realizedCompleteTypeProfile_eq_iff.mpr h

/-- The realizations in `M` of the complete type of a finite tuple over `A`.
-/
def typeRealizations
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (tuple : M.Assignment domain) : Set (M.Assignment domain) :=
  {image | TuplesHaveSameTypeOver M A domain tuple image}

theorem mem_typeRealizations_iff
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)}
    {arity : ℕ} {domain : Context L arity}
    {tuple image : M.Assignment domain} :
    image ∈ typeRealizations M A domain tuple ↔
      TuplesHaveSameTypeOver M A domain tuple image :=
  Iff.rfl

/-- The orbit of a finite tuple under automorphisms fixing `A` pointwise. -/
def tupleAutomorphismOrbit
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (tuple : M.Assignment domain) : Set (M.Assignment domain) :=
  {image | ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
    automorphism.Fixes A ∧
      automorphism.toEmbedding.mapAssignment tuple = image}

theorem mem_tupleAutomorphismOrbit_iff
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)}
    {arity : ℕ} {domain : Context L arity}
    {tuple image : M.Assignment domain} :
    image ∈ tupleAutomorphismOrbit M A domain tuple ↔
      ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
        automorphism.Fixes A ∧
          automorphism.toEmbedding.mapAssignment tuple = image :=
  Iff.rfl

/-- Automorphic images over `A` have the same complete type over `A`. -/
theorem tupleAutomorphismOrbit_subset_typeRealizations
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (tuple : M.Assignment domain) :
    tupleAutomorphismOrbit M A domain tuple ⊆
      typeRealizations M A domain tuple := by
  rintro image ⟨automorphism, hfixes, rfl⟩
  change TuplesHaveSameTypeOver M A domain tuple
    (automorphism.toEmbedding.mapAssignment tuple)
  rw [tuplesHaveSameTypeOver_iff]
  apply realizedCompleteTypeProfile_eq_iff.mp
  funext formula
  exact formula.value_isomorphism automorphism
    (liftedSubsetParameter M A) (liftedSubsetParameter M A)
    (fun sort name ↦ by
      exact hfixes sort name.down.1 name.down.2) tuple

/-- Strong homogeneity sends any tuple to every realization of its type over
a small base. -/
theorem typeRealizations_subset_tupleAutomorphismOrbit
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (tuple : M.Assignment domain)
    (hsmall : #(Σ sort, LiftedSubsetNames M A sort) < kappa) :
    typeRealizations M A domain tuple ⊆
      tupleAutomorphismOrbit M A domain tuple := by
  intro image himage
  have hsame : ParameterizedTuplesHaveSameType
      M.toPrestructure M.toPrestructure
        (liftedSubsetParameter M A) (liftedSubsetParameter M A)
          tuple image :=
    tuplesHaveSameTypeOver_iff.mp himage
  obtain ⟨automorphism, hautomorphism⟩ := hhomogeneous
    (ExtendedParameters (LiftedSubsetNames M A) domain)
    (extendedParameters_small domain hinfinite hsmall)
    (extendParameterInterpretation (liftedSubsetParameter M A) tuple)
    (extendParameterInterpretation (liftedSubsetParameter M A) image)
    hsame.extendParameters
  refine ⟨automorphism, ?_, ?_⟩
  · intro sort value hvalue
    let name : LiftedSubsetNames M A sort := ULift.up ⟨value, hvalue⟩
    simpa only [name, liftedSubsetParameter,
      extendParameterInterpretation, ULift.down_up] using
        hautomorphism sort (Sum.inl name)
  · funext i
    simpa only [Embedding.mapAssignment,
      extendParameterInterpretation] using
        hautomorphism (domain i)
          (Sum.inr (Context.Variable.ofIndex i))

/-- In a strongly homogeneous structure, a finite tuple's orbit over a small
base is exactly the set of realizations of its complete type over that base.
-/
theorem tupleAutomorphismOrbit_eq_typeRealizations
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (tuple : M.Assignment domain)
    (hsmall : #(Σ sort, LiftedSubsetNames M A sort) < kappa) :
    tupleAutomorphismOrbit M A domain tuple =
      typeRealizations M A domain tuple :=
  Set.Subset.antisymm
    (tupleAutomorphismOrbit_subset_typeRealizations M A domain tuple)
    (typeRealizations_subset_tupleAutomorphismOrbit hhomogeneous hinfinite
      A domain tuple hsmall)

/-- Same type over a small base is equivalent to transport by an
automorphism fixing that base pointwise. -/
theorem tuplesHaveSameTypeOver_iff_exists_automorphism
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (first second : M.Assignment domain)
    (hsmall : #(Σ sort, LiftedSubsetNames M A sort) < kappa) :
    TuplesHaveSameTypeOver M A domain first second ↔
      ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
        automorphism.Fixes A ∧
          automorphism.toEmbedding.mapAssignment first = second := by
  change second ∈ typeRealizations M A domain first ↔
    second ∈ tupleAutomorphismOrbit M A domain first
  rw [tupleAutomorphismOrbit_eq_typeRealizations hhomogeneous hinfinite
    A domain first hsmall]

/-- The realization set of a complete finite-tuple type in a structure is
metrically closed. -/
theorem isClosed_typeRealizations
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (tuple : M.Assignment domain) :
    IsClosed (typeRealizations M A domain tuple) := by
  change IsClosed {image |
    CompleteTypeSpace.realizedType M.toPrestructure
        (liftedSubsetParameter M A) tuple =
      CompleteTypeSpace.realizedType M.toPrestructure
        (liftedSubsetParameter M A) image}
  exact isClosed_eq
    continuous_const
    (CompleteTypeSpace.continuous_realizedType
      (M := M.toPrestructure) (parameter := liftedSubsetParameter M A))

namespace Prestructure

/-- A singleton assignment varies continuously with its unique value. -/
theorem continuous_singletonAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) :
    Continuous (M.singletonAssignment sort) := by
  apply continuous_pi
  intro i
  exact continuous_id

end Prestructure

/-- The realizations in `M` of the complete one-type of a point over `A`. -/
def pointTypeRealizations
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort) : Set (M.Carrier sort) :=
  {image | TuplesHaveSameTypeOver M A (Context.singleton sort)
    (M.toPrestructure.singletonAssignment sort point)
    (M.toPrestructure.singletonAssignment sort image)}

/-- Complete one-type realization sets are metrically closed. -/
theorem isClosed_pointTypeRealizations
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort) :
    IsClosed (pointTypeRealizations M A sort point) := by
  change IsClosed {image |
    CompleteTypeSpace.realizedType M.toPrestructure
        (liftedSubsetParameter M A)
          (M.toPrestructure.singletonAssignment sort point) =
      CompleteTypeSpace.realizedType M.toPrestructure
        (liftedSubsetParameter M A)
          (M.toPrestructure.singletonAssignment sort image)}
  exact isClosed_eq continuous_const
    (CompleteTypeSpace.continuous_realizedType.comp
      (M.toPrestructure.continuous_singletonAssignment sort))

/-- In a strongly homogeneous structure, a point's automorphism orbit over a
small base is exactly the realization set of its complete one-type. -/
theorem automorphismOrbit_eq_pointTypeRealizations
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    automorphismOrbit M A sort point =
      pointTypeRealizations M A sort point := by
  ext image
  constructor
  · rintro ⟨automorphism, hfixes, hmap⟩
    change TuplesHaveSameTypeOver M A (Context.singleton sort)
      (M.toPrestructure.singletonAssignment sort point)
      (M.toPrestructure.singletonAssignment sort image)
    apply (tuplesHaveSameTypeOver_iff_exists_automorphism hhomogeneous
      hinfinite A (Context.singleton sort)
      (M.toPrestructure.singletonAssignment sort point)
      (M.toPrestructure.singletonAssignment sort image) hsmall).2
    refine ⟨automorphism, hfixes, ?_⟩
    funext i
    simpa only [Embedding.mapAssignment,
      Prestructure.singletonAssignment] using hmap
  · intro htype
    change TuplesHaveSameTypeOver M A (Context.singleton sort)
      (M.toPrestructure.singletonAssignment sort point)
      (M.toPrestructure.singletonAssignment sort image) at htype
    obtain ⟨automorphism, hfixes, hmap⟩ :=
      (tuplesHaveSameTypeOver_iff_exists_automorphism hhomogeneous
        hinfinite A (Context.singleton sort)
        (M.toPrestructure.singletonAssignment sort point)
        (M.toPrestructure.singletonAssignment sort image) hsmall).1 htype
    refine ⟨automorphism, hfixes, ?_⟩
    have := congrFun hmap 0
    simpa only [Embedding.mapAssignment,
      Prestructure.singletonAssignment] using this

/-- In a strongly homogeneous structure, the realization set over a small
base of the type of an algebraic point is compact. -/
theorem isCompact_pointTypeRealizations_of_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hpoint : point ∈ algebraicClosure M A sort) :
    IsCompact (pointTypeRealizations M A sort point) := by
  obtain ⟨set, hcompact, _hpoint, horbit, _hdefinable⟩ :=
    exists_compact_definableSet_automorphismOrbit_subset hpoint
  apply hcompact.of_isClosed_subset
    (isClosed_pointTypeRealizations M A sort point)
  intro image himage
  apply horbit
  rw [automorphismOrbit_eq_pointTypeRealizations hhomogeneous hinfinite
    A sort point hsmall]
  exact himage

/-- Consequently, the automorphism orbit over a small base of every algebraic
point is itself compact. -/
theorem isCompact_automorphismOrbit_of_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hpoint : point ∈ algebraicClosure M A sort) :
    IsCompact (automorphismOrbit M A sort point) := by
  rw [automorphismOrbit_eq_pointTypeRealizations hhomogeneous hinfinite
    A sort point hsmall]
  exact isCompact_pointTypeRealizations_of_mem_algebraicClosure
    hhomogeneous hinfinite A hsmall hpoint

namespace UniversalDomain

/-- Same type over a small base in a universal domain is equivalent to
transport by an automorphism fixing the base. -/
theorem tuplesHaveSameTypeOver_iff_exists_automorphism
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w x}}
    (U : UniversalDomain.{u, v, w, x} L theory kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (U.model.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (first second : U.model.Assignment domain)
    (hsmall : U.Small (LiftedSubsetNames U.model A)) :
    TuplesHaveSameTypeOver U.model A domain first second ↔
      ∃ automorphism : Isomorphism U.model.toPrestructure
          U.model.toPrestructure,
        automorphism.Fixes A ∧
          automorphism.toEmbedding.mapAssignment first = second :=
  ContinuousLogic.tuplesHaveSameTypeOver_iff_exists_automorphism
    U.stronglyHomogeneous hinfinite A domain first second hsmall

/-- The orbit over a small base of an algebraic point in a universal domain
is compact. -/
theorem isCompact_automorphismOrbit_of_mem_algebraicClosure
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w x}}
    (U : UniversalDomain.{u, v, w, x} L theory kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (U.model.Carrier sort)) {sort : L.SortType}
    {point : U.model.Carrier sort}
    (hsmall : U.Small (LiftedSubsetNames U.model A))
    (hpoint : point ∈ algebraicClosure U.model A sort) :
    IsCompact (automorphismOrbit U.model A sort point) :=
  ContinuousLogic.isCompact_automorphismOrbit_of_mem_algebraicClosure
    U.stronglyHomogeneous hinfinite A hsmall hpoint

end UniversalDomain

end
end ContinuousLogic
