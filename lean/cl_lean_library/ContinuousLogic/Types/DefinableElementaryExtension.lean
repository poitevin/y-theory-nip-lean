import ContinuousLogic.Types.DefinableMaps

/-!
# Definable closure and elementary extensions

This module transports subset-valued parameter families along elementary
embeddings.  It proves extension and restriction of definable predicates,
preservation and reflection of definable closure, exact invariance for a
complete elementary substructure, and `dcl_N(e(M)) = e(M)`.
-/

namespace ContinuousLogic

noncomputable section

open Set

universe u v w x y z

namespace ElementaryEmbedding

/-- The sortwise image of a parameter subset under an elementary embedding. -/
def parameterImage {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    Set (N.Carrier sort) :=
  embedding sort '' A sort

/-- A source parameter as a name in its sortwise image. -/
def toParameterImage {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (name : A sort) : embedding.parameterImage A sort :=
  ⟨embedding sort name.1, name.1, name.2, rfl⟩

/-- Choose a source name witnessing membership in a sortwise parameter image. -/
noncomputable def parameterImagePreimage {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (name : embedding.parameterImage A sort) : A sort :=
  ⟨Classical.choose name.2, (Classical.choose_spec name.2).1⟩

@[simp]
theorem map_parameterImagePreimage {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (name : embedding.parameterImage A sort) :
    embedding sort (embedding.parameterImagePreimage A sort name).1 = name.1 :=
  (Classical.choose_spec name.2).2

@[simp]
theorem parameterImage_univ {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (sort : L.SortType) :
    embedding.parameterImage
        (fun _ ↦ Set.univ : ∀ sort, Set (M.Carrier sort)) sort =
      Set.range (embedding sort) := by
  simp only [parameterImage, Set.image_univ]

end ElementaryEmbedding

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
  {A : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}

/-- Extend a predicate over `A` to the elementary extension, with the legal
parameter names exposed as the actual sortwise image of `A`. -/
noncomputable def extendToParameterImage
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L (fun sort ↦ A sort) domain
      M.toPrestructure (fun _ name ↦ name.1)) :
    StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort) domain N.toPrestructure
      (fun _ name ↦ name.1) :=
  (predicate.extend embedding).reindexParameters
    (embedding.toParameterImage A)

@[simp]
theorem extendToParameterImage_apply
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L (fun sort ↦ A sort) domain
      M.toPrestructure (fun _ name ↦ name.1))
    (tuple : N.toPrestructure.Assignment domain) :
    predicate.extendToParameterImage embedding tuple =
      predicate.extend embedding tuple :=
  rfl

/-- Reinterpret actual image names through their chosen source preimages. -/
noncomputable def alignParameterImage
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort) domain N.toPrestructure
      (fun _ name ↦ name.1)) :
    StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort) domain N.toPrestructure
      (fun sort name ↦ embedding sort
        (embedding.parameterImagePreimage A sort name).1) where
  toFun := predicate.toFun
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      predicate.exists_formula_uniformly_close hε
    refine ⟨formula, fun tuple ↦ ?_⟩
    simpa only [ElementaryEmbedding.map_parameterImagePreimage] using
      hformula tuple

@[simp]
theorem alignParameterImage_toFun
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort) domain N.toPrestructure
      (fun _ name ↦ name.1)) :
    (predicate.alignParameterImage embedding).toFun = predicate.toFun :=
  rfl

/-- Restrict a predicate over the image of `A` back to `M`, translating every
image name through a chosen source witness. -/
noncomputable def restrictFromParameterImage
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort) domain N.toPrestructure
      (fun _ name ↦ name.1)) :
    StructureDefinablePredicate L (fun sort ↦ A sort) domain
      M.toPrestructure (fun _ name ↦ name.1) :=
  ((predicate.alignParameterImage embedding).restrict embedding).reindexParameters
    (embedding.parameterImagePreimage A)

@[simp]
theorem restrictFromParameterImage_apply
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort) domain N.toPrestructure
      (fun _ name ↦ name.1))
    (tuple : M.toPrestructure.Assignment domain) :
    predicate.restrictFromParameterImage embedding tuple =
      predicate (embedding.toEmbedding.mapAssignment tuple) := by
  simp only [restrictFromParameterImage, reindexParameters_toFun,
    restrict_apply, alignParameterImage_toFun]

/-- Infimum quantification commutes with restriction from an actual parameter
image. -/
theorem iInf_restrictFromParameterImage_mapAssignment
    {bound : L.SortType}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (predicate : StructureDefinablePredicate L
      (fun sort ↦ embedding.parameterImage A sort)
      (Context.cons bound domain) N.toPrestructure (fun _ name ↦ name.1))
    (tuple : M.toPrestructure.Assignment domain) :
    predicate.iInf (embedding.toEmbedding.mapAssignment tuple) =
      (predicate.restrictFromParameterImage embedding).iInf tuple := by
  simpa only [restrictFromParameterImage, reindexParameters_toFun,
    alignParameterImage_toFun] using
      StructureDefinablePredicate.iInf_restrict_mapAssignment embedding
        (predicate.alignParameterImage embedding) tuple

end StructureDefinablePredicate

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
  {A : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}

/-- Every predicate definable over `A` has a definable extension over the
sortwise image of `A` along an elementary embedding. -/
theorem exists_extension_parameterImage
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {predicate : M.toPrestructure.Assignment domain → TruthValue}
    (hpredicate : IsDefinablePredicateOver M.toPrestructure A domain predicate) :
    ∃ extension : N.toPrestructure.Assignment domain → TruthValue,
      IsDefinablePredicateOver N.toPrestructure
          (embedding.parameterImage A) domain extension ∧
        ∀ tuple, extension (embedding.toEmbedding.mapAssignment tuple) =
          predicate tuple := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  let extension := definable.extendToParameterImage embedding
  refine ⟨extension, ⟨extension, rfl⟩, fun tuple ↦ ?_⟩
  change definable.extend embedding
      (embedding.toEmbedding.mapAssignment tuple) = predicate tuple
  rw [definable.extend_mapAssignment embedding]
  exact congrFun hdefinable tuple

/-- Restriction along an elementary embedding reflects definability from the
sortwise image of `A` back to `A`. -/
theorem restrict_parameterImage
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {predicate : N.toPrestructure.Assignment domain → TruthValue}
    (hpredicate : IsDefinablePredicateOver N.toPrestructure
      (embedding.parameterImage A) domain predicate) :
    IsDefinablePredicateOver M.toPrestructure A domain
      (fun tuple ↦ predicate (embedding.toEmbedding.mapAssignment tuple)) := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  let restriction := definable.restrictFromParameterImage embedding
  refine ⟨restriction, ?_⟩
  funext tuple
  rw [StructureDefinablePredicate.restrictFromParameterImage_apply]
  exact congrFun hdefinable (embedding.toEmbedding.mapAssignment tuple)

end IsDefinablePredicateOver

/-- Canonical extension carries the normalized distance to a source point to
the normalized distance to its image. -/
theorem StructureDefinablePredicate.extend_eq_pointDistancePredicate
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    {Parameters : L.SortType → Type z}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M.toPrestructure parameter)
    (point : M.Carrier sort)
    (hpredicate : predicate.toFun =
      pointDistancePredicate M.toPrestructure sort point)
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure) :
    (predicate.extend embedding).toFun =
      pointDistancePredicate N.toPrestructure sort (embedding sort point) := by
  let sourceAll : StructureDefinablePredicate L
      (fun sort ↦ M.Carrier sort) (Context.singleton sort) M.toPrestructure
      (fun _ point ↦ point) :=
    predicate.reindexParameters parameter
  let extendedAll : StructureDefinablePredicate L
      (fun sort ↦ M.Carrier sort) (Context.singleton sort) N.toPrestructure
      (fun sort point ↦ embedding sort point) :=
    (predicate.extend embedding).reindexParameters parameter
  let targetPoint : StructureDefinablePredicate L
      (fun sort ↦ M.Carrier sort) (Context.singleton sort) N.toPrestructure
      (fun sort point ↦ embedding sort point) :=
    StructureDefinablePredicate.ofFormula
      (ParameterizedFormula.pointDistanceParameter point)
  have hextended : extendedAll = sourceAll.extend embedding := by
    apply StructureDefinablePredicate.extend_unique sourceAll embedding
    intro tuple
    exact predicate.extend_mapAssignment embedding tuple
  have htarget : targetPoint = sourceAll.extend embedding := by
    apply StructureDefinablePredicate.extend_unique sourceAll embedding
    intro tuple
    change normalizedDistance N.toPrestructure sort
        (embedding sort (tuple 0)) (embedding sort point) = predicate tuple
    rw [congrFun hpredicate tuple]
    exact (normalizedDistance_eq_iff_nndist_eq N.toPrestructure
      M.toPrestructure sort _ _ _ _).2
        ((embedding.toEmbedding.isometry sort).nndist_eq _ _)
  have hfunctions := congrArg StructureDefinablePredicate.toFun
    (hextended.trans htarget.symm)
  simpa only [extendedAll, targetPoint,
    StructureDefinablePredicate.reindexParameters_toFun,
    ParameterizedFormula.value_pointDistanceParameter,
    pointDistancePredicate] using hfunctions

/-- Definability of an embedded source point over the image of `A` reflects
back to definability of the original point over `A`. -/
theorem ElementaryEmbedding.mem_definableClosure_of_map_mem
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hpoint : embedding sort point ∈
      definableClosure N (embedding.parameterImage A) sort) :
    point ∈ definableClosure M A sort := by
  have hrestriction := IsDefinablePredicateOver.restrict_parameterImage
    (A := A) embedding hpoint
  obtain ⟨predicate, hpredicate⟩ := hrestriction
  refine ⟨predicate, ?_⟩
  funext tuple
  rw [hpredicate]
  change normalizedDistance N.toPrestructure sort
      (embedding sort (tuple 0)) (embedding sort point) =
    normalizedDistance M.toPrestructure sort (tuple 0) point
  exact (normalizedDistance_eq_iff_nndist_eq N.toPrestructure
    M.toPrestructure sort _ _ _ _).2
      ((embedding.toEmbedding.isometry sort).nndist_eq _ _)

/-- An elementary embedding carries `dcl_M(A)` into `dcl_N(e(A))`. -/
theorem ElementaryEmbedding.map_mem_definableClosure
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hpoint : point ∈ definableClosure M A sort) :
    embedding sort point ∈
      definableClosure N (embedding.parameterImage A) sort := by
  obtain ⟨predicate, hpredicate⟩ := hpoint
  let extension := predicate.extendToParameterImage embedding
  refine ⟨extension, ?_⟩
  exact predicate.extend_eq_pointDistancePredicate point hpredicate embedding

/-- A complete structure has closed image under every elementary embedding. -/
theorem ElementaryEmbedding.isClosed_range_of_complete
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (sort : L.SortType) [CompleteSpace (M.Carrier sort)] :
    IsClosed (Set.range (embedding sort)) := by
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
  exact (embedding.toEmbedding.isometry sort).isClosedEmbedding.isClosed_range

/-- In a complete elementary substructure, every ambient point definable over
the embedded full source already lies in the source image. -/
theorem ElementaryEmbedding.definableClosure_parameterImage_univ_subset_range
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (sort : L.SortType) [CompleteSpace (M.Carrier sort)] :
    definableClosure N
        (embedding.parameterImage
          (fun _ ↦ Set.univ : ∀ sort, Set (M.Carrier sort))) sort ⊆
      Set.range (embedding sort) := by
  intro point hpoint
  obtain ⟨predicate, hpredicate⟩ := hpoint
  let quantified := predicate.reindexVariables
    (Context.Renaming.singletonToHead
      (domain := Context.empty L) sort)
  let emptyM : M.toPrestructure.Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  let emptyN : N.toPrestructure.Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  have hempty : embedding.toEmbedding.mapAssignment emptyM = emptyN := by
    funext i
    exact Fin.elim0 i
  have hquantified (value : N.Carrier sort) :
      quantified (Fin.cons value emptyN) =
        pointDistancePredicate N.toPrestructure sort point
          (N.toPrestructure.singletonAssignment sort value) := by
    rw [StructureDefinablePredicate.reindexVariables_apply,
      Context.Renaming.pullAssignment_singletonToHead]
    exact congrFun hpredicate
      (N.toPrestructure.singletonAssignment sort value)
  have hambientInf : quantified.iInf emptyN = trueValue := by
    apply le_antisymm
    · apply iInf_le_of_le point
      rw [hquantified]
      exact le_of_eq <|
        (pointDistancePredicate_eq_trueValue_iff N sort point point).2 rfl
    · exact bot_le
  have hinvariance :=
    StructureDefinablePredicate.iInf_restrictFromParameterImage_mapAssignment
      (A := fun _ ↦ Set.univ) embedding quantified emptyM
  have hsourceInf :
      (quantified.restrictFromParameterImage embedding).iInf emptyM =
        trueValue := by
    rw [hempty] at hinvariance
    rw [← hinvariance]
    exact hambientInf
  have hinf :
      (⨅ value : M.Carrier sort,
        normalizedDistance N.toPrestructure sort
          (embedding sort value) point) = trueValue := by
    rw [← hsourceInf]
    apply iInf_congr
    intro value
    change normalizedDistance N.toPrestructure sort
        (embedding sort value) point =
      quantified.restrictFromParameterImage embedding
        (Fin.cons value emptyM)
    rw [StructureDefinablePredicate.restrictFromParameterImage_apply]
    rw [Embedding.mapAssignment_cons]
    have htuple := congrArg
      (fun suffix : N.toPrestructure.Assignment (Context.empty L) ↦
        (Fin.cons (embedding sort value) suffix :
          N.toPrestructure.Assignment
            (Context.cons sort (Context.empty L)))) hempty
    change normalizedDistance N.toPrestructure sort
        (embedding sort value) point = quantified
      ((fun suffix : N.toPrestructure.Assignment (Context.empty L) ↦
          (Fin.cons (embedding sort value) suffix :
            N.toPrestructure.Assignment
              (Context.cons sort (Context.empty L))))
        (embedding.toEmbedding.mapAssignment emptyM))
    rw [htuple]
    rw [hquantified]
    rfl
  have hclosure : point ∈ closure (Set.range (embedding sort)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hbound : 0 < (L.metricBound sort : ℝ) := by
      exact_mod_cast L.metricBound_pos sort
    have hnormalized : 0 < ε / (L.metricBound sort : ℝ) :=
      div_pos hε hbound
    have hinfReal :
        (⨅ value : M.Carrier sort,
          (normalizedDistance N.toPrestructure sort
            (embedding sort value) point : ℝ)) = 0 := by
      rw [← Set.Icc.coe_iInf zero_le_one, hinf]
      rfl
    have hlt :
        (⨅ value : M.Carrier sort,
          (normalizedDistance N.toPrestructure sort
            (embedding sort value) point : ℝ)) <
          ε / (L.metricBound sort : ℝ) := by
      rw [hinfReal]
      exact hnormalized
    obtain ⟨value, hvalue⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨embedding sort value, ⟨value, rfl⟩, ?_⟩
    change dist point (embedding sort value) < ε
    rw [dist_comm]
    change dist (embedding sort value) point /
        (L.metricBound sort : ℝ) < _ at hvalue
    exact (div_lt_div_iff_of_pos_right hbound).mp hvalue
  rw [(embedding.isClosed_range_of_complete sort).closure_eq] at hclosure
  exact hclosure

/-- The image of a complete elementary substructure is exactly its definable
closure inside the ambient structure. -/
@[simp]
theorem ElementaryEmbedding.definableClosure_parameterImage_univ
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (sort : L.SortType) [CompleteSpace (M.Carrier sort)] :
    definableClosure N
        (embedding.parameterImage
          (fun _ ↦ Set.univ : ∀ sort, Set (M.Carrier sort))) sort =
      Set.range (embedding sort) := by
  apply Set.Subset.antisymm
  · exact embedding.definableClosure_parameterImage_univ_subset_range sort
  · rw [← embedding.parameterImage_univ sort]
    exact subset_definableClosure N
      (embedding.parameterImage
        (fun _ ↦ Set.univ : ∀ sort, Set (M.Carrier sort))) sort

/-- Definable closure commutes exactly with passage from a complete
elementary substructure to its ambient structure. -/
theorem ElementaryEmbedding.parameterImage_definableClosure
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    [CompleteSpace (M.Carrier sort)] :
    embedding.parameterImage (fun sort ↦ definableClosure M A sort) sort =
      definableClosure N (embedding.parameterImage A) sort := by
  apply Set.Subset.antisymm
  · rintro _ ⟨point, hpoint, rfl⟩
    exact embedding.map_mem_definableClosure A sort point hpoint
  · intro point hpoint
    have hparameters : ∀ parameterSort,
        embedding.parameterImage A parameterSort ⊆
          embedding.parameterImage
            (fun _ ↦ Set.univ : ∀ sort, Set (M.Carrier sort)) parameterSort := by
      intro parameterSort _ himage
      obtain ⟨source, _, rfl⟩ := himage
      exact ⟨source, Set.mem_univ source, rfl⟩
    have hfull := definableClosure_mono N hparameters sort hpoint
    obtain ⟨source, hsource⟩ :=
      embedding.definableClosure_parameterImage_univ_subset_range sort hfull
    subst point
    exact ⟨source,
      embedding.mem_definableClosure_of_map_mem A sort source hpoint, rfl⟩

end
end ContinuousLogic
