import ContinuousLogic.Types.DistancePredicateCriterion
import ContinuousLogic.Types.AlgebraicClosure

/-!
# Algebraic closure and elementary embeddings

This module proves exact transport of algebraic closure along complete
elementary embeddings, the one-sort form of BBHU Proposition 10.5.
-/

namespace ContinuousLogic

noncomputable section

open Set

universe u v w x y

/-- The forward half of BBHU Proposition 10.5: an algebraic source point
remains algebraic over the image parameter family. -/
theorem ElementaryEmbedding.map_mem_algebraicClosure
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ parameterSort, Set (M.Carrier parameterSort))
    (sort : L.SortType) [CompleteSpace (M.Carrier sort)]
    [CompleteSpace (N.Carrier sort)] (point : M.Carrier sort)
    (hpoint : point ∈ algebraicClosure M A sort) :
    embedding sort point ∈
      algebraicClosure N (embedding.parameterImage A) sort := by
  letI : T0Space (M.Carrier sort) :=
    ⟨fun {_ _} h ↦ M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : T0Space (N.Carrier sort) :=
    ⟨fun {_ _} h ↦ N.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (M.Carrier sort) :=
    MetricSpace.ofT0PseudoMetricSpace (M.Carrier sort)
  letI : MetricSpace (N.Carrier sort) :=
    MetricSpace.ofT0PseudoMetricSpace (N.Carrier sort)
  obtain ⟨set, hcompact, hpointSet, hdefinable⟩ := hpoint
  have hnonempty : set.Nonempty := ⟨point, hpointSet⟩
  have hclosed : IsClosed set := hcompact.isClosed
  obtain ⟨predicate, hpredicate⟩ := hdefinable
  let extension := predicate.extendToParameterImage embedding
  let ambientSet : Set (N.Carrier sort) := extension.sortZeroSet
  have hambientDistance : extension.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort ambientSet (tuple 0) := by
    funext tuple
    change predicate.extend embedding tuple =
      normalizedSetDistance N.toPrestructure sort
        (predicate.extend embedding).sortZeroSet (tuple 0)
    exact predicate.extend_eq_normalizedSetDistance_sortZeroSet
      set hnonempty hpredicate embedding tuple
  have hambientDefinable :
      IsDefinableSetOver N (embedding.parameterImage A) ambientSet :=
    ⟨extension, hambientDistance⟩
  have hambientContinuous : Continuous (fun value : N.Carrier sort ↦
      extension (N.toPrestructure.singletonAssignment sort value)) := by
    apply extension.uniformContinuous.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    exact continuous_id
  have hambientClosed : IsClosed ambientSet := by
    change IsClosed {value : N.Carrier sort |
      extension (N.toPrestructure.singletonAssignment sort value) = trueValue}
    exact isClosed_singleton.preimage hambientContinuous
  have hpreimage : embedding sort ⁻¹' ambientSet = set := by
    ext sourcePoint
    change extension (N.toPrestructure.singletonAssignment sort
        (embedding sort sourcePoint)) = trueValue ↔ sourcePoint ∈ set
    have hsingleton : N.toPrestructure.singletonAssignment sort
        (embedding sort sourcePoint) =
          embedding.toEmbedding.mapAssignment
            (M.toPrestructure.singletonAssignment sort sourcePoint) := by
      funext i
      fin_cases i
      rfl
    change predicate.extend embedding
        (N.toPrestructure.singletonAssignment sort
          (embedding sort sourcePoint)) = trueValue ↔ sourcePoint ∈ set
    rw [hsingleton, StructureDefinablePredicate.extend_mapAssignment,
      congrFun hpredicate
        (M.toPrestructure.singletonAssignment sort sourcePoint)]
    exact normalizedSetDistance_eq_trueValue_iff_mem
      M.toPrestructure sort hnonempty hclosed sourcePoint
  have hpreimageCompact : IsCompact (embedding sort ⁻¹' ambientSet) := by
    rw [hpreimage]
    exact hcompact
  have hambientSubsetRange : ambientSet ⊆ Set.range (embedding sort) :=
    hambientDefinable.subset_range_of_isCompact_preimage
      embedding A sort hambientClosed hpreimageCompact
  have hambientEq : ambientSet = embedding sort '' set := by
    apply Set.Subset.antisymm
    · intro ambientPoint hambientPoint
      obtain ⟨sourcePoint, rfl⟩ := hambientSubsetRange hambientPoint
      exact ⟨sourcePoint,
        (Set.ext_iff.mp hpreimage sourcePoint).mp hambientPoint, rfl⟩
    · rintro _ ⟨sourcePoint, hsourcePoint, rfl⟩
      exact (Set.ext_iff.mp hpreimage sourcePoint).mpr hsourcePoint
  have hambientCompact : IsCompact ambientSet := by
    rw [hambientEq]
    exact hcompact.image (embedding.toEmbedding.isometry sort).continuous
  refine ⟨ambientSet, hambientCompact, ?_, hambientDefinable⟩
  rw [hambientEq]
  exact ⟨point, hpointSet, rfl⟩

/-- Exact algebraic-closure transport along a complete elementary embedding,
the full one-sort form of BBHU Proposition 10.5. -/
theorem ElementaryEmbedding.parameterImage_algebraicClosure
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ parameterSort, Set (M.Carrier parameterSort))
    (sort : L.SortType) [CompleteSpace (M.Carrier sort)]
    [CompleteSpace (N.Carrier sort)] :
    embedding sort '' algebraicClosure M A sort =
      algebraicClosure N (embedding.parameterImage A) sort := by
  letI : T0Space (N.Carrier sort) :=
    ⟨fun {_ _} h ↦ N.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (N.Carrier sort) :=
    MetricSpace.ofT0PseudoMetricSpace (N.Carrier sort)
  apply Set.Subset.antisymm
  · rintro _ ⟨point, hpoint, rfl⟩
    exact embedding.map_mem_algebraicClosure A sort point hpoint
  · intro ambientPoint hambientPoint
    obtain ⟨set, hcompact, hambientPointSet, hdefinable⟩ := hambientPoint
    have hpreimageCompact :=
      embedding.isCompact_preimage_of_complete sort hcompact
    have hsubsetRange := hdefinable.subset_range_of_isCompact_preimage
      embedding A sort hcompact.isClosed hpreimageCompact
    obtain ⟨point, hmap⟩ := hsubsetRange hambientPointSet
    refine ⟨point, ?_, hmap⟩
    apply embedding.mem_algebraicClosure_of_map_mem A sort point
    rw [hmap]
    exact ⟨set, hcompact, hambientPointSet, hdefinable⟩

end

end ContinuousLogic
