import ContinuousLogic.Types.CompactZeroSet
import ContinuousLogic.Types.DefinableElementaryExtension

/-!
# Definable-set restriction along elementary embeddings

This module proves the full single-sort definable-set restriction theorem and
the compact-set containment theorem needed for algebraic-closure invariance.
Its witness functional is the exact `E1` approximation from BBHU Proposition
9.12, and elementarity transports its zero infimum to the source.  Geometric
witness iteration and completeness prove BBHU Proposition 9.18 for nonempty
closed sets; finite compact nets and canonical-extension uniform bounds then
prove BBHU Proposition 10.4, all without a saturation hypothesis.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set

universe u v w x y z

namespace Connective

/-- The BBHU distance-predicate witness error
`max(P(y), |P(x) - d(x,y)|)`. -/
noncomputable def distancePredicateWitnessError : Connective 3 :=
  ofContinuous
    (fun values ↦ values 0 ⊔
      ⟨dist (values 1) (values 2), dist_nonneg,
        truthValue_dist_le_one (values 1) (values 2)⟩)
    ((continuous_apply 0).max <| by
      apply continuous_induced_rng.2
      exact (continuous_apply 1).dist (continuous_apply 2))

@[simp]
theorem distancePredicateWitnessError_apply
    (values : Fin 3 → TruthValue) :
    distancePredicateWitnessError values = values 0 ⊔
      ⟨dist (values 1) (values 2), dist_nonneg,
        truthValue_dist_le_one (values 1) (values 2)⟩ :=
  rfl

end Connective

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- The two-variable BBHU witness error, with candidate `y` at the head and
the point `x` in the singleton tail. -/
noncomputable def distancePredicateWitness {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter) :
    StructureDefinablePredicate L Parameters
      (Context.cons sort (Context.singleton sort)) M parameter :=
  let pairDomain := Context.cons sort (Context.singleton sort)
  let yValue := predicate.reindexVariables
    (Context.Renaming.singletonToHead
      (domain := Context.singleton sort) sort)
  let xValue := predicate.reindexVariables
    (Context.Renaming.weaken sort)
  let pairDistance : StructureDefinablePredicate L Parameters pairDomain M
      parameter :=
    .ofFormula (ParameterizedFormula.twoPointDistance
      (Parameters := Parameters))
  StructureDefinablePredicate.applyConnective
    Connective.distancePredicateWitnessError
      ![yValue, xValue, pairDistance]

/-- Infimum of the BBHU witness error over the candidate point `y`. -/
noncomputable def distancePredicateWitnessInf {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter) :
    StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter :=
  predicate.distancePredicateWitness.iInf

@[simp]
theorem distancePredicateWitness_apply {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (value : M.Carrier sort)
    (tuple : M.Assignment (Context.singleton sort)) :
    predicate.distancePredicateWitness (Fin.cons value tuple) =
      predicate (M.singletonAssignment sort value) ⊔
        ⟨dist (predicate tuple)
            (normalizedDistance M sort value (tuple 0)),
          dist_nonneg,
          truthValue_dist_le_one (predicate tuple)
            (normalizedDistance M sort value (tuple 0))⟩ := by
  unfold distancePredicateWitness
  dsimp only [StructureDefinablePredicate.applyConnective,
    StructureDefinablePredicate.reindexVariables,
    StructureDefinablePredicate.ofFormula,
    Connective.distancePredicateWitnessError_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Context.Renaming.pullAssignment_singletonToHead]
  congr 2

@[simp]
theorem distancePredicateWitnessInf_apply {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (tuple : M.Assignment (Context.singleton sort)) :
    predicate.distancePredicateWitnessInf tuple =
      ⨅ value : M.Carrier sort,
        predicate (M.singletonAssignment sort value) ⊔
          ⟨dist (predicate tuple)
              (normalizedDistance M sort value (tuple 0)),
            dist_nonneg,
            truthValue_dist_le_one (predicate tuple)
              (normalizedDistance M sort value (tuple 0))⟩ := by
  unfold distancePredicateWitnessInf
  apply iInf_congr
  intro value
  exact distancePredicateWitness_apply predicate value tuple

/-- The BBHU witness infimum is zero for distance to any nonempty set;
compactness is not needed because approximate nearest points suffice. -/
theorem distancePredicateWitnessInf_eq_trueValue_of_setDistance
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (set : Set (M.Carrier sort)) (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance M sort set (tuple 0))
    (tuple : M.Assignment (Context.singleton sort)) :
    predicate.distancePredicateWitnessInf tuple = trueValue := by
  apply Subtype.ext
  apply le_antisymm
  · change (↑(predicate.distancePredicateWitnessInf tuple) : ℝ) ≤ 0
    apply le_of_forall_pos_le_add
    intro ε hε
    have hbound : 0 < (L.metricBound sort : ℝ) := by
      exact_mod_cast L.metricBound_pos sort
    have hinfStrict : Metric.infDist (tuple 0) set <
        Metric.infDist (tuple 0) set + (L.metricBound sort : ℝ) * ε := by
      exact lt_add_of_pos_right _ (mul_pos hbound hε)
    obtain ⟨point, hpoint, hpointNear⟩ :=
      (Metric.infDist_lt_iff hnonempty).mp hinfStrict
    have hinfLe : Metric.infDist (tuple 0) set ≤ dist (tuple 0) point :=
      Metric.infDist_le_dist_of_mem hpoint
    have hpointZero : predicate (M.singletonAssignment sort point) =
        trueValue := by
      rw [congrFun hpredicate (M.singletonAssignment sort point)]
      exact (normalizedSetDistance_eq_trueValue_iff_mem_closure M sort
        hnonempty point).2 (subset_closure hpoint)
    have herror : dist (predicate tuple)
        (normalizedDistance M sort point (tuple 0)) < ε := by
      rw [congrFun hpredicate tuple]
      change |(normalizedSetDistance M sort set (tuple 0) : ℝ) -
        (normalizedDistance M sort point (tuple 0) : ℝ)| < ε
      rw [normalizedSetDistance_coe_of_nonempty M sort hnonempty]
      simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
      rw [dist_comm point]
      rw [← sub_div, abs_div, abs_of_pos hbound]
      have habs : |Metric.infDist (tuple 0) set - dist (tuple 0) point| =
          dist (tuple 0) point - Metric.infDist (tuple 0) set := by
        calc
          |Metric.infDist (tuple 0) set - dist (tuple 0) point| =
              -(Metric.infDist (tuple 0) set - dist (tuple 0) point) :=
            abs_of_nonpos (sub_nonpos.mpr hinfLe)
          _ = dist (tuple 0) point - Metric.infDist (tuple 0) set := by ring
      calc
        |Metric.infDist (tuple 0) set - dist (tuple 0) point| /
            (L.metricBound sort : ℝ) =
            (dist (tuple 0) point - Metric.infDist (tuple 0) set) /
              (L.metricBound sort : ℝ) := by congr
        _ < ε := by
          apply (div_lt_iff₀ hbound).2
          rw [mul_comm]
          exact (sub_lt_iff_lt_add).2 (by
            simpa only [add_comm] using hpointNear)
    have hinfLeWitness : predicate.distancePredicateWitnessInf tuple ≤
        predicate.distancePredicateWitness (Fin.cons point tuple) := by
      rw [distancePredicateWitnessInf_apply, distancePredicateWitness_apply]
      exact iInf_le_of_le point le_rfl
    calc
      (↑(predicate.distancePredicateWitnessInf tuple) : ℝ) ≤
          (predicate.distancePredicateWitness
            (Fin.cons point tuple) : ℝ) := hinfLeWitness
      _ = max 0 (dist (predicate tuple)
          (normalizedDistance M sort point (tuple 0))) := by
        rw [distancePredicateWitness_apply, hpointZero]
        rfl
      _ ≤ ε := by
        rw [max_eq_right dist_nonneg]
        exact herror.le
      _ = 0 + ε := by ring
  · exact (predicate.distancePredicateWitnessInf tuple).2.1

/-- A compact set-distance predicate satisfies the exact BBHU witness
infimum identity. -/
theorem distancePredicateWitnessInf_eq_trueValue_of_compactSetDistance
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (set : Set (M.Carrier sort)) (hcompact : IsCompact set)
    (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance M sort set (tuple 0))
    (tuple : M.Assignment (Context.singleton sort)) :
    predicate.distancePredicateWitnessInf tuple = trueValue := by
  rw [distancePredicateWitnessInf_apply]
  obtain ⟨point, hpoint, hnearest⟩ :=
    hcompact.exists_infDist_eq_dist hnonempty (tuple 0)
  apply le_antisymm
  · apply iInf_le_of_le point
    have hpointZero : predicate (M.singletonAssignment sort point) =
        trueValue := by
      rw [congrFun hpredicate (M.singletonAssignment sort point)]
      exact (normalizedSetDistance_eq_trueValue_iff_mem_closure M sort
        hnonempty point).2 (subset_closure hpoint)
    have hdistance : normalizedDistance M sort point (tuple 0) =
        predicate tuple := by
      rw [congrFun hpredicate tuple]
      apply Subtype.ext
      rw [normalizedSetDistance_coe_of_nonempty M sort hnonempty]
      simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
      rw [hnearest, dist_comm]
    have herror :
        (⟨dist (predicate tuple)
            (normalizedDistance M sort point (tuple 0)),
          dist_nonneg,
          truthValue_dist_le_one (predicate tuple)
            (normalizedDistance M sort point (tuple 0))⟩ : TruthValue) =
          trueValue := by
      apply Subtype.ext
      rw [hdistance]
      exact dist_self _
    rw [hpointZero, herror]
    simp
  · exact bot_le

/-- Elementarity reflects arbitrarily good BBHU distance-predicate witnesses
from a compact ambient set into the source. -/
theorem exists_restricted_distancePredicateWitness_of_compactSetDistance
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    (predicate : StructureDefinablePredicate L
      (fun parameterSort ↦ embedding.parameterImage A parameterSort)
      (Context.singleton sort) N.toPrestructure (fun _ name ↦ name.1))
    (set : Set (N.Carrier sort)) (hcompact : IsCompact set)
    (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort set (tuple 0))
    (tuple : M.toPrestructure.Assignment (Context.singleton sort))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ value : M.Carrier sort,
      (predicate (N.toPrestructure.singletonAssignment sort
        (embedding sort value)) : ℝ) < ε ∧
      dist
        (predicate (embedding.toEmbedding.mapAssignment tuple))
        (normalizedDistance M.toPrestructure sort value (tuple 0)) < ε := by
  let witness := predicate.distancePredicateWitness
  have hambient : predicate.distancePredicateWitnessInf
      (embedding.toEmbedding.mapAssignment tuple) = trueValue :=
    predicate.distancePredicateWitnessInf_eq_trueValue_of_compactSetDistance
      set hcompact hnonempty hpredicate
        (embedding.toEmbedding.mapAssignment tuple)
  have hinvariance :=
    StructureDefinablePredicate.iInf_restrictFromParameterImage_mapAssignment
      (A := A) embedding witness tuple
  have hsource : (witness.restrictFromParameterImage embedding).iInf tuple =
      trueValue := by
    rw [← hinvariance]
    exact hambient
  obtain ⟨value, hvalue⟩ := exists_lt_iInf_add
    (fun value : M.Carrier sort ↦
      witness.restrictFromParameterImage embedding (Fin.cons value tuple))
    ε hε
  have hinfReal :
      (↑(⨅ value : M.Carrier sort,
        witness.restrictFromParameterImage embedding
          (Fin.cons value tuple)) : ℝ) = 0 := by
    change ((↑((witness.restrictFromParameterImage embedding).iInf tuple) :
      ℝ)) = 0
    rw [hsource]
    rfl
  rw [hinfReal, zero_add] at hvalue
  rw [StructureDefinablePredicate.restrictFromParameterImage_apply,
    Embedding.mapAssignment_cons,
    distancePredicateWitness_apply] at hvalue
  have hnormalized :
      normalizedDistance N.toPrestructure sort (embedding sort value)
          ((embedding.toEmbedding.mapAssignment tuple) 0) =
        normalizedDistance M.toPrestructure sort value (tuple 0) := by
    exact (normalizedDistance_eq_iff_nndist_eq N.toPrestructure
      M.toPrestructure sort _ _ _ _).2
        ((embedding.toEmbedding.isometry sort).nndist_eq value (tuple 0))
  change max
      (predicate (N.toPrestructure.singletonAssignment sort
        (embedding sort value)) : ℝ)
      (dist (predicate (embedding.toEmbedding.mapAssignment tuple))
        (normalizedDistance N.toPrestructure sort (embedding sort value)
          ((embedding.toEmbedding.mapAssignment tuple) 0))) < ε at hvalue
  rw [hnormalized] at hvalue
  exact ⟨value, (le_max_left _ _).trans_lt hvalue,
    (le_max_right _ _).trans_lt hvalue⟩

/-- Elementarity reflects arbitrarily good BBHU distance-predicate witnesses
from any nonempty ambient set into the source. -/
theorem exists_restricted_distancePredicateWitness_of_setDistance
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    (predicate : StructureDefinablePredicate L
      (fun parameterSort ↦ embedding.parameterImage A parameterSort)
      (Context.singleton sort) N.toPrestructure (fun _ name ↦ name.1))
    (set : Set (N.Carrier sort)) (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort set (tuple 0))
    (tuple : M.toPrestructure.Assignment (Context.singleton sort))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ value : M.Carrier sort,
      (predicate (N.toPrestructure.singletonAssignment sort
        (embedding sort value)) : ℝ) < ε ∧
      dist
        (predicate (embedding.toEmbedding.mapAssignment tuple))
        (normalizedDistance M.toPrestructure sort value (tuple 0)) < ε := by
  let witness := predicate.distancePredicateWitness
  have hambient : predicate.distancePredicateWitnessInf
      (embedding.toEmbedding.mapAssignment tuple) = trueValue :=
    predicate.distancePredicateWitnessInf_eq_trueValue_of_setDistance
      set hnonempty hpredicate (embedding.toEmbedding.mapAssignment tuple)
  have hinvariance :=
    StructureDefinablePredicate.iInf_restrictFromParameterImage_mapAssignment
      (A := A) embedding witness tuple
  have hsource : (witness.restrictFromParameterImage embedding).iInf tuple =
      trueValue := by
    rw [← hinvariance]
    exact hambient
  obtain ⟨value, hvalue⟩ := exists_lt_iInf_add
    (fun value : M.Carrier sort ↦
      witness.restrictFromParameterImage embedding (Fin.cons value tuple))
    ε hε
  have hinfReal :
      (↑(⨅ value : M.Carrier sort,
        witness.restrictFromParameterImage embedding
          (Fin.cons value tuple)) : ℝ) = 0 := by
    change ((↑((witness.restrictFromParameterImage embedding).iInf tuple) :
      ℝ)) = 0
    rw [hsource]
    rfl
  rw [hinfReal, zero_add] at hvalue
  rw [StructureDefinablePredicate.restrictFromParameterImage_apply,
    Embedding.mapAssignment_cons,
    distancePredicateWitness_apply] at hvalue
  have hnormalized :
      normalizedDistance N.toPrestructure sort (embedding sort value)
          ((embedding.toEmbedding.mapAssignment tuple) 0) =
        normalizedDistance M.toPrestructure sort value (tuple 0) := by
    exact (normalizedDistance_eq_iff_nndist_eq N.toPrestructure
      M.toPrestructure sort _ _ _ _).2
        ((embedding.toEmbedding.isometry sort).nndist_eq value (tuple 0))
  change max
      (predicate (N.toPrestructure.singletonAssignment sort
        (embedding sort value)) : ℝ)
      (dist (predicate (embedding.toEmbedding.mapAssignment tuple))
        (normalizedDistance N.toPrestructure sort (embedding sort value)
          ((embedding.toEmbedding.mapAssignment tuple) 0))) < ε at hvalue
  rw [hnormalized] at hvalue
  exact ⟨value, (le_max_left _ _).trans_lt hvalue,
    (le_max_right _ _).trans_lt hvalue⟩

/-- For a compact ambient definable set, every source point has a nearest
point in the source preimage whose distance is the restricted ambient
distance predicate.  This is the compact sequential core of BBHU 9.18. -/
theorem exists_preimage_normalizedDistance_eq_of_compactSetDistance
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)]
    (predicate : StructureDefinablePredicate L
      (fun parameterSort ↦ embedding.parameterImage A parameterSort)
      (Context.singleton sort) N.toPrestructure (fun _ name ↦ name.1))
    (set : Set (N.Carrier sort)) (hcompact : IsCompact set)
    (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort set (tuple 0))
    (tuple : M.toPrestructure.Assignment (Context.singleton sort)) :
    ∃ point : M.Carrier sort,
      embedding sort point ∈ set ∧
      normalizedDistance M.toPrestructure sort point (tuple 0) =
        predicate (embedding.toEmbedding.mapAssignment tuple) := by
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
  let error : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have herrorPos (n : ℕ) : 0 < error n := by
    dsimp only [error]
    positivity
  choose sourcePoint hsourceSmall hsourceError using fun n ↦
    predicate.exists_restricted_distancePredicateWitness_of_compactSetDistance
      embedding set hcompact hnonempty hpredicate tuple (herrorPos n)
  choose targetPoint htargetMem hnearest using fun n ↦
    hcompact.exists_infDist_eq_dist hnonempty
      (embedding sort (sourcePoint n))
  obtain ⟨limit, hlimitMem, subsequence, hsubsequence,
      htargetTendsto⟩ := hcompact.tendsto_subseq htargetMem
  have herrorTendsto : Tendsto error atTop (nhds 0) := by
    simpa only [error] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsubsequenceAtTop : Tendsto subsequence atTop atTop :=
    hsubsequence.tendsto_atTop
  have herrorSubsequence :
      Tendsto (fun n ↦ error (subsequence n)) atTop (nhds 0) :=
    herrorTendsto.comp hsubsequenceAtTop
  have hboundNonneg : 0 ≤ (L.metricBound sort : ℝ) := by positivity
  have hsourceTargetDist (n : ℕ) :
      dist (embedding sort (sourcePoint n)) (targetPoint n) ≤
        (L.metricBound sort : ℝ) * error n := by
    calc
      dist (embedding sort (sourcePoint n)) (targetPoint n) =
          (L.metricBound sort : ℝ) *
            (predicate (N.toPrestructure.singletonAssignment sort
              (embedding sort (sourcePoint n))) : ℝ) := by
        rw [congrFun hpredicate (N.toPrestructure.singletonAssignment sort
          (embedding sort (sourcePoint n)))]
        simp only [Prestructure.singletonAssignment_zero]
        rw [normalizedSetDistance_coe_of_nonempty N.toPrestructure sort
          hnonempty]
        rw [hnearest]
        conv_rhs => rw [mul_comm]
        rw [div_mul_cancel₀ _ (by
          exact_mod_cast L.metricBound_ne_zero sort)]
      _ ≤ (L.metricBound sort : ℝ) * error n :=
        mul_le_mul_of_nonneg_left (hsourceSmall n).le hboundNonneg
  have hsourceTargetTendsto : Tendsto
      (fun n ↦ dist
        (embedding sort (sourcePoint (subsequence n)))
        (targetPoint (subsequence n))) atTop (nhds 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hsourceTargetDist (subsequence n))
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul herrorSubsequence)
  have himageTendsto : Tendsto
      (fun n ↦ embedding sort (sourcePoint (subsequence n)))
      atTop (nhds limit) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle
        (embedding sort (sourcePoint (subsequence n)))
        (targetPoint (subsequence n)) limit)
    simpa only [Function.comp_apply, add_zero] using
      hsourceTargetTendsto.add
        (tendsto_iff_dist_tendsto_zero.mp htargetTendsto)
  have hlimitRange : limit ∈ Set.range (embedding sort) :=
    (embedding.isClosed_range_of_complete sort).mem_of_tendsto himageTendsto
      (Eventually.of_forall fun n ↦
        Set.mem_range_self (sourcePoint (subsequence n)))
  obtain ⟨point, hpoint⟩ := hlimitRange
  have hsourceTendsto : Tendsto
      (fun n ↦ sourcePoint (subsequence n)) atTop (nhds point) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have himageDist := tendsto_iff_dist_tendsto_zero.mp himageTendsto
    simpa only [← hpoint, (embedding.toEmbedding.isometry sort).dist_eq]
      using himageDist
  have hnormalizedTendsto : Tendsto
      (fun n ↦ normalizedDistance M.toPrestructure sort
        (sourcePoint (subsequence n)) (tuple 0)) atTop
      (nhds (predicate (embedding.toEmbedding.mapAssignment tuple))) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by
        simpa only [dist_comm] using
          (hsourceError (subsequence n)).le)
    exact herrorSubsequence
  have hnormalizedLimit : Tendsto
      (fun n ↦ normalizedDistance M.toPrestructure sort
        (sourcePoint (subsequence n)) (tuple 0)) atTop
      (nhds (normalizedDistance M.toPrestructure sort point (tuple 0))) := by
    have hcontinuous : Continuous (fun value : M.Carrier sort ↦
        normalizedDistance M.toPrestructure sort value (tuple 0)) := by
      apply continuous_induced_rng.2
      change Continuous (fun value : M.Carrier sort ↦
        dist value (tuple 0) / (L.metricBound sort : ℝ))
      fun_prop
    exact hcontinuous.continuousAt.tendsto.comp hsourceTendsto
  refine ⟨point, ?_, tendsto_nhds_unique hnormalizedLimit
    hnormalizedTendsto⟩
  rw [hpoint]
  exact hlimitMem

/-- The compact ambient distance predicate restricts exactly to the distance
to the source preimage. -/
theorem restricted_compactSetDistance_eq_normalizedSetDistance
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)]
    (predicate : StructureDefinablePredicate L
      (fun parameterSort ↦ embedding.parameterImage A parameterSort)
      (Context.singleton sort) N.toPrestructure (fun _ name ↦ name.1))
    (set : Set (N.Carrier sort)) (hcompact : IsCompact set)
    (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort set (tuple 0))
    (tuple : M.toPrestructure.Assignment (Context.singleton sort)) :
    predicate (embedding.toEmbedding.mapAssignment tuple) =
      normalizedSetDistance M.toPrestructure sort
        (embedding sort ⁻¹' set) (tuple 0) := by
  obtain ⟨point, hpoint, hpointDistance⟩ :=
    predicate.exists_preimage_normalizedDistance_eq_of_compactSetDistance
      embedding set hcompact hnonempty hpredicate tuple
  have hpreimage : (embedding sort ⁻¹' set).Nonempty := ⟨point, hpoint⟩
  apply le_antisymm
  · change (predicate (embedding.toEmbedding.mapAssignment tuple) : ℝ) ≤
        (normalizedSetDistance M.toPrestructure sort
          (embedding sort ⁻¹' set) (tuple 0) : ℝ)
    rw [congrFun hpredicate (embedding.toEmbedding.mapAssignment tuple),
      normalizedSetDistance_coe_of_nonempty N.toPrestructure sort hnonempty,
      normalizedSetDistance_coe_of_nonempty M.toPrestructure sort hpreimage]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      Metric.infDist ((embedding.toEmbedding.mapAssignment tuple) 0) set ≤
          Metric.infDist ((embedding.toEmbedding.mapAssignment tuple) 0)
            (embedding sort '' (embedding sort ⁻¹' set)) := by
        apply Metric.infDist_le_infDist_of_subset
        · rintro _ ⟨value, hvalue, rfl⟩
          exact hvalue
        · exact hpreimage.image _
      _ = Metric.infDist (tuple 0) (embedding sort ⁻¹' set) := by
        exact Metric.infDist_image
          (embedding.toEmbedding.isometry sort)
  · have hle := normalizedSetDistance_le_normalizedDistance
        M.toPrestructure sort hpreimage (tuple 0) hpoint
    have hsymm : normalizedDistance M.toPrestructure sort (tuple 0) point =
        predicate (embedding.toEmbedding.mapAssignment tuple) := by
      rw [← hpointDistance]
      apply Subtype.ext
      simp only [normalizedDistance_coe, NNReal.coe_div, nndist_comm]
    rw [hsymm] at hle
    exact hle

/-- The full single-sort BBHU Proposition 9.18 restriction identity.
Completeness turns iterated `E1` witnesses into a zero of the restricted
predicate.  Closedness is explicit because `IsDefinableSetOver` records the
distance predicate but does not itself package the closed-set premise in
BBHU's definition. -/
theorem restricted_setDistance_eq_normalizedSetDistance
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)]
    (predicate : StructureDefinablePredicate L
      (fun parameterSort ↦ embedding.parameterImage A parameterSort)
      (Context.singleton sort) N.toPrestructure (fun _ name ↦ name.1))
    (set : Set (N.Carrier sort)) (hnonempty : set.Nonempty)
    (hclosed : IsClosed set)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort set (tuple 0))
    (tuple : M.toPrestructure.Assignment (Context.singleton sort)) :
    predicate (embedding.toEmbedding.mapAssignment tuple) =
      normalizedSetDistance M.toPrestructure sort
        (embedding sort ⁻¹' set) (tuple 0) := by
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
  let sourcePredicate : M.Carrier sort → TruthValue := fun point ↦
    predicate (N.toPrestructure.singletonAssignment sort
      (embedding sort point))
  have hclose : ∀ (initial : M.Carrier sort) {ε : ℝ}, 0 < ε →
      ∃ limit : M.Carrier sort,
        embedding sort limit ∈ set ∧
        (normalizedDistance M.toPrestructure sort initial limit : ℝ) <
          (sourcePredicate initial : ℝ) + ε := by
    intro initial ε hε
    let scale : ℝ := ε / 8
    have hscale : 0 < scale := by dsimp only [scale]; positivity
    let error : ℕ → ℝ := fun n ↦ scale / 2 ^ n
    have herrorPos (n : ℕ) : 0 < error n := by
      dsimp only [error]
      positivity
    let next : ℕ → M.Carrier sort → M.Carrier sort := fun n point ↦
      Classical.choose
        (predicate.exists_restricted_distancePredicateWitness_of_setDistance
          embedding set hnonempty hpredicate
          (M.toPrestructure.singletonAssignment sort point) (herrorPos n))
    have hnext (n : ℕ) (point : M.Carrier sort) :
        (sourcePredicate (next n point) : ℝ) < error n ∧
        dist (sourcePredicate point)
          (normalizedDistance M.toPrestructure sort (next n point) point) <
            error n := by
      exact Classical.choose_spec
        (predicate.exists_restricted_distancePredicateWitness_of_setDistance
          embedding set hnonempty hpredicate
          (M.toPrestructure.singletonAssignment sort point) (herrorPos n))
    let sequence : ℕ → M.Carrier sort := fun n ↦
      Nat.recOn n initial (fun n point ↦ next n point)
    have hsequence_zero : sequence 0 = initial := rfl
    have hsequence_succ (n : ℕ) : sequence (n + 1) = next n (sequence n) := by
      simp only [sequence]
    have hsmall (n : ℕ) :
        (sourcePredicate (sequence (n + 1)) : ℝ) < error n := by
      rw [hsequence_succ]
      exact (hnext n (sequence n)).1
    have hnormalizedStep (n : ℕ) :
        (normalizedDistance M.toPrestructure sort
          (sequence (n + 1)) (sequence n) : ℝ) <
          (sourcePredicate (sequence n) : ℝ) + error n := by
      have hdist := (hnext n (sequence n)).2
      rw [hsequence_succ]
      change |(sourcePredicate (sequence n) : ℝ) -
        (normalizedDistance M.toPrestructure sort
          (next n (sequence n)) (sequence n) : ℝ)| < error n at hdist
      have habs := abs_sub_lt_iff.mp hdist
      linarith
    have htailStep (n : ℕ) :
        dist (sequence (n + 1)) (sequence (n + 2)) ≤
          (3 * (L.metricBound sort : ℝ) * scale) / 2 / 2 ^ n := by
      have hnormalized := hnormalizedStep (n + 1)
      have hprevious := hsmall n
      have hnormalized' :
          (normalizedDistance M.toPrestructure sort
            (sequence (n + 2)) (sequence (n + 1)) : ℝ) <
            (sourcePredicate (sequence (n + 1)) : ℝ) + error (n + 1) := by
        simpa only [Nat.add_assoc, one_add_one_eq_two] using hnormalized
      change dist (sequence (n + 2)) (sequence (n + 1)) /
          (L.metricBound sort : ℝ) <
        (sourcePredicate (sequence (n + 1)) : ℝ) + error (n + 1)
        at hnormalized'
      have hbound : 0 < (L.metricBound sort : ℝ) := by
        exact_mod_cast L.metricBound_pos sort
      have hstepStrict : dist (sequence (n + 1)) (sequence (n + 2)) <
          (L.metricBound sort : ℝ) * (error n + error (n + 1)) := by
        rw [div_lt_iff₀ hbound] at hnormalized'
        calc
          dist (sequence (n + 1)) (sequence (n + 2)) <
              (L.metricBound sort : ℝ) *
                ((sourcePredicate (sequence (n + 1)) : ℝ) + error (n + 1)) :=
            by simpa only [dist_comm, mul_comm] using hnormalized'
          _ < (L.metricBound sort : ℝ) * (error n + error (n + 1)) := by
            gcongr
      apply hstepStrict.le.trans_eq
      dsimp only [error]
      ring
    have htailCauchy : CauchySeq (fun n ↦ sequence (n + 1)) :=
      cauchySeq_of_le_geometric_two htailStep
    obtain ⟨limit, hlimit⟩ := cauchySeq_tendsto_of_complete htailCauchy
    have htailDistance : dist (sequence 1) limit ≤
        3 * (L.metricBound sort : ℝ) * scale := by
      exact dist_le_of_le_geometric_two_of_tendsto₀ htailStep hlimit
    have herrorTendsto : Tendsto error atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop
          (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa only [error, div_eq_mul_inv, inv_pow, mul_zero] using
        (tendsto_const_nhds.mul hpow : Tendsto
          (fun n : ℕ ↦ scale * ((2 : ℝ)⁻¹) ^ n) atTop (nhds (scale * 0)))
    have hsourceTendsto : Tendsto
        (fun n ↦ (sourcePredicate (sequence (n + 1)) : ℝ)) atTop
        (nhds 0) := by
      apply squeeze_zero
        (fun n ↦ (sourcePredicate (sequence (n + 1))).2.1)
        (fun n ↦ (hsmall n).le)
      exact herrorTendsto
    have hsourceContinuous : Continuous sourcePredicate := by
      apply predicate.uniformContinuous.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i
      exact (embedding.toEmbedding.isometry sort).continuous
    have hsourceLimit : Tendsto
        (fun n ↦ (sourcePredicate (sequence (n + 1)) : ℝ)) atTop
        (nhds (sourcePredicate limit : ℝ)) := by
      exact continuous_subtype_val.continuousAt.tendsto.comp
        (hsourceContinuous.continuousAt.tendsto.comp hlimit)
    have hlimitZeroReal : (sourcePredicate limit : ℝ) = 0 :=
      tendsto_nhds_unique hsourceLimit hsourceTendsto
    have hlimitZero : sourcePredicate limit = trueValue := by
      apply Subtype.ext
      exact hlimitZeroReal
    have hlimitSet : embedding sort limit ∈ set := by
      rw [show sourcePredicate limit =
          normalizedSetDistance N.toPrestructure sort set
            (embedding sort limit) by
        change predicate (N.toPrestructure.singletonAssignment sort
          (embedding sort limit)) = _
        exact congrFun hpredicate _] at hlimitZero
      exact (normalizedSetDistance_eq_trueValue_iff_mem
        N.toPrestructure sort hnonempty hclosed (embedding sort limit)).1
          hlimitZero
    have hinitialStep :
        (normalizedDistance M.toPrestructure sort initial (sequence 1) : ℝ) <
          (sourcePredicate initial : ℝ) + scale := by
      have hstep := hnormalizedStep 0
      simpa only [hsequence_zero, Nat.zero_add, error, pow_zero, div_one,
        normalizedDistance_coe, NNReal.coe_div, coe_nndist, dist_comm]
        using hstep
    have hbound : 0 < (L.metricBound sort : ℝ) := by
      exact_mod_cast L.metricBound_pos sort
    have htailNormalized :
        (normalizedDistance M.toPrestructure sort (sequence 1) limit : ℝ) ≤
          3 * scale := by
      change dist (sequence 1) limit / (L.metricBound sort : ℝ) ≤ _
      rw [div_le_iff₀ hbound]
      nlinarith
    refine ⟨limit, hlimitSet, ?_⟩
    calc
      (normalizedDistance M.toPrestructure sort initial limit : ℝ) ≤
          (normalizedDistance M.toPrestructure sort initial (sequence 1) : ℝ) +
            (normalizedDistance M.toPrestructure sort (sequence 1) limit : ℝ) := by
        change dist initial limit / (L.metricBound sort : ℝ) ≤
          dist initial (sequence 1) / (L.metricBound sort : ℝ) +
            dist (sequence 1) limit / (L.metricBound sort : ℝ)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hbound.le
      _ < (sourcePredicate initial : ℝ) + scale + 3 * scale :=
        add_lt_add_of_lt_of_le hinitialStep htailNormalized
      _ < (sourcePredicate initial : ℝ) + ε := by
        dsimp only [scale]
        linarith
  obtain ⟨preimagePoint, hpreimagePoint, _⟩ := hclose (tuple 0) zero_lt_one
  have hpreimage : (embedding sort ⁻¹' set).Nonempty :=
    ⟨preimagePoint, hpreimagePoint⟩
  apply Subtype.ext
  apply le_antisymm
  · rw [congrFun hpredicate (embedding.toEmbedding.mapAssignment tuple),
      normalizedSetDistance_coe_of_nonempty N.toPrestructure sort hnonempty,
      normalizedSetDistance_coe_of_nonempty M.toPrestructure sort hpreimage]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      Metric.infDist ((embedding.toEmbedding.mapAssignment tuple) 0) set ≤
          Metric.infDist ((embedding.toEmbedding.mapAssignment tuple) 0)
            (embedding sort '' (embedding sort ⁻¹' set)) := by
        apply Metric.infDist_le_infDist_of_subset
        · rintro _ ⟨value, hvalue, rfl⟩
          exact hvalue
        · exact hpreimage.image _
      _ = Metric.infDist (tuple 0) (embedding sort ⁻¹' set) := by
        exact Metric.infDist_image (embedding.toEmbedding.isometry sort)
  · change (normalizedSetDistance M.toPrestructure sort
        (embedding sort ⁻¹' set) (tuple 0) : ℝ) ≤
      (predicate (embedding.toEmbedding.mapAssignment tuple) : ℝ)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨point, hpoint, hpointClose⟩ := hclose (tuple 0) hε
    calc
      (normalizedSetDistance M.toPrestructure sort
          (embedding sort ⁻¹' set) (tuple 0) : ℝ) ≤
          (normalizedDistance M.toPrestructure sort (tuple 0) point : ℝ) :=
        normalizedSetDistance_le_normalizedDistance M.toPrestructure sort
          hpreimage (tuple 0) hpoint
      _ ≤ (sourcePredicate (tuple 0) : ℝ) + ε := hpointClose.le
      _ = (predicate (embedding.toEmbedding.mapAssignment tuple) : ℝ) + ε := by
        have hvalue : sourcePredicate (tuple 0) =
            predicate (embedding.toEmbedding.mapAssignment tuple) := by
          change predicate (N.toPrestructure.singletonAssignment sort
            (embedding sort (tuple 0))) =
              predicate (embedding.toEmbedding.mapAssignment tuple)
          apply congrArg predicate.toFun
          funext i
          fin_cases i
          rfl
        rw [hvalue]

/-- The full restriction identity recovers BBHU Proposition 9.18(3): a
nonempty ambient closed definable set meets every complete elementary
substructure containing its parameter base. -/
theorem preimage_nonempty_of_setDistance
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)]
    (predicate : StructureDefinablePredicate L
      (fun parameterSort ↦ embedding.parameterImage A parameterSort)
      (Context.singleton sort) N.toPrestructure (fun _ name ↦ name.1))
    (set : Set (N.Carrier sort)) (hnonempty : set.Nonempty)
    (hclosed : IsClosed set)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance N.toPrestructure sort set (tuple 0)) :
    (embedding sort ⁻¹' set).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let quantified := predicate.reindexVariables
    (Context.Renaming.singletonToHead
      (domain := Context.empty L) sort)
  let emptyM : M.toPrestructure.Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  let emptyN : N.toPrestructure.Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  have hemptyAssignment : embedding.toEmbedding.mapAssignment emptyM = emptyN := by
    funext i
    exact Fin.elim0 i
  have hnonemptySet := hnonempty
  obtain ⟨ambientPoint, hambientPoint⟩ := hnonempty
  have hambientInf : quantified.iInf emptyN = trueValue := by
    apply le_antisymm
    · apply iInf_le_of_le ambientPoint
      rw [StructureDefinablePredicate.reindexVariables_apply,
        Context.Renaming.pullAssignment_singletonToHead]
      have hzero : (Fin.cons ambientPoint emptyN :
          N.toPrestructure.Assignment
            (Context.cons sort (Context.empty L))) 0 = ambientPoint := rfl
      rw [hzero]
      rw [congrFun hpredicate
        (N.toPrestructure.singletonAssignment sort ambientPoint)]
      apply le_of_eq
      simpa using
        (normalizedSetDistance_eq_trueValue_iff_mem_closure
          N.toPrestructure sort hnonemptySet ambientPoint).2
            (subset_closure hambientPoint)
    · exact bot_le
  have hinvariance :=
    StructureDefinablePredicate.iInf_restrictFromParameterImage_mapAssignment
      (A := A) embedding quantified emptyM
  have hsourceInf :
      (quantified.restrictFromParameterImage embedding).iInf emptyM =
        trueValue := by
    rw [← hinvariance, hemptyAssignment]
    exact hambientInf
  obtain ⟨sourcePoint, hsourcePoint⟩ := exists_lt_iInf_add
    (fun point : M.Carrier sort ↦
      quantified.restrictFromParameterImage embedding
        (Fin.cons point emptyM)) (1 / 2 : ℝ) (by norm_num)
  have hinfReal :
      (↑((quantified.restrictFromParameterImage embedding).iInf emptyM) : ℝ) =
        0 := by rw [hsourceInf]; rfl
  change (↑(quantified.restrictFromParameterImage embedding
      (Fin.cons sourcePoint emptyM)) : ℝ) <
    (↑((quantified.restrictFromParameterImage embedding).iInf emptyM) : ℝ) +
      1 / 2 at hsourcePoint
  rw [hinfReal] at hsourcePoint
  rw [StructureDefinablePredicate.restrictFromParameterImage_apply]
    at hsourcePoint
  rw [StructureDefinablePredicate.reindexVariables_apply]
    at hsourcePoint
  rw [Context.Renaming.pullAssignment_singletonToHead]
    at hsourcePoint
  rw [Embedding.mapAssignment_cons] at hsourcePoint
  have hrestriction :=
    predicate.restricted_setDistance_eq_normalizedSetDistance
      embedding set hnonemptySet hclosed hpredicate
        (M.toPrestructure.singletonAssignment sort sourcePoint)
  rw [hempty, normalizedSetDistance_empty] at hrestriction
  have htuple : embedding.toEmbedding.mapAssignment
      (M.toPrestructure.singletonAssignment sort sourcePoint) =
        N.toPrestructure.singletonAssignment sort (embedding sort sourcePoint) := by
    funext i
    fin_cases i
    rfl
  have hzero : (Fin.cons (embedding sort sourcePoint)
      (embedding.toEmbedding.mapAssignment emptyM) :
        N.toPrestructure.Assignment
          (Context.cons sort (Context.empty L))) 0 =
      embedding sort sourcePoint := rfl
  rw [hzero, ← htuple, hrestriction] at hsourcePoint
  norm_num at hsourcePoint

end StructureDefinablePredicate

/-- A nonempty closed definable set restricts to a definable preimage along
an elementary embedding from a complete source sort.  This is the full
single-sort BBHU Proposition 9.18 restriction statement. -/
theorem IsDefinableSetOver.preimage_of_elementaryEmbedding
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)] {set : Set (N.Carrier sort)}
    (hdefinable : IsDefinableSetOver N (embedding.parameterImage A) set)
    (hnonempty : set.Nonempty) (hclosed : IsClosed set) :
    IsDefinableSetOver M A (embedding sort ⁻¹' set) := by
  obtain ⟨predicate, hpredicate⟩ := hdefinable
  let restriction := predicate.restrictFromParameterImage embedding
  refine ⟨restriction, ?_⟩
  funext tuple
  rw [StructureDefinablePredicate.restrictFromParameterImage_apply]
  exact predicate.restricted_setDistance_eq_normalizedSetDistance
    embedding set hnonempty hclosed hpredicate tuple

/-- A nonempty compact definable set restricts to a definable preimage along
an elementary embedding from a complete source sort. -/
theorem IsDefinableSetOver.preimage_of_compact_elementaryEmbedding
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)] {set : Set (N.Carrier sort)}
    (hdefinable : IsDefinableSetOver N (embedding.parameterImage A) set)
    (hcompact : IsCompact set) (hnonempty : set.Nonempty) :
    IsDefinableSetOver M A (embedding sort ⁻¹' set) := by
  obtain ⟨predicate, hpredicate⟩ := hdefinable
  let restriction := predicate.restrictFromParameterImage embedding
  refine ⟨restriction, ?_⟩
  funext tuple
  rw [StructureDefinablePredicate.restrictFromParameterImage_apply]
  exact predicate.restricted_compactSetDistance_eq_normalizedSetDistance
    embedding set hcompact hnonempty hpredicate tuple

/-- BBHU Proposition 10.4 in one sort: a closed ambient definable set whose
preimage in a complete elementary substructure is compact is contained in
the elementary image. -/
theorem IsDefinableSetOver.subset_range_of_isCompact_preimage
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    [CompleteSpace (M.Carrier sort)]
    {set : Set (N.Carrier sort)}
    (hdefinable : IsDefinableSetOver N (embedding.parameterImage A) set)
    (hclosed : IsClosed set)
    (hcompact : IsCompact (embedding sort ⁻¹' set)) :
    set ⊆ Set.range (embedding sort) := by
  intro point hpoint
  have hnonempty : set.Nonempty := ⟨point, hpoint⟩
  obtain ⟨predicate, hpredicate⟩ := hdefinable
  have hpreimageNonempty : (embedding sort ⁻¹' set).Nonempty :=
    predicate.preimage_nonempty_of_setDistance embedding set
      hnonempty hclosed hpredicate
  let restrictionA := predicate.restrictFromParameterImage embedding
  let sourcePredicate : StructureDefinablePredicate L
      (fun parameterSort ↦ M.Carrier parameterSort)
      (Context.singleton sort) M.toPrestructure (fun _ value ↦ value) :=
    restrictionA.reindexParameters
      (fun parameterSort (name : A parameterSort) ↦ name.1)
  let alignedTarget := predicate.alignParameterImage embedding
  let targetPredicate : StructureDefinablePredicate L
      (fun parameterSort ↦ M.Carrier parameterSort)
      (Context.singleton sort) N.toPrestructure
      (fun parameterSort value ↦ embedding parameterSort value) :=
    alignedTarget.reindexParameters
      (fun parameterSort
        (name : embedding.parameterImage A parameterSort) ↦
          (embedding.parameterImagePreimage A parameterSort name).1)
  have htargetExtension : targetPredicate = sourcePredicate.extend embedding := by
    apply StructureDefinablePredicate.extend_unique sourcePredicate embedding
    intro sourceTuple
    rfl
  have hsourceDistance (sourceTuple :
      M.toPrestructure.Assignment (Context.singleton sort)) :
      sourcePredicate sourceTuple = normalizedSetDistance M.toPrestructure sort
        (embedding sort ⁻¹' set) (sourceTuple 0) := by
    change predicate (embedding.toEmbedding.mapAssignment sourceTuple) = _
    exact predicate.restricted_setDistance_eq_normalizedSetDistance
      embedding set hnonempty hclosed hpredicate sourceTuple
  have htargetDistance (targetTuple :
      N.toPrestructure.Assignment (Context.singleton sort)) :
      targetPredicate targetTuple = normalizedSetDistance N.toPrestructure sort
        set (targetTuple 0) := by
    change predicate targetTuple = _
    exact congrFun hpredicate targetTuple
  have hclosedRange := embedding.isClosed_range_of_complete sort
  rw [← hclosedRange.closure_eq]
  rw [Metric.mem_closure_iff]
  intro ε hε
  let radius : ℝ := ε / 2
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  obtain ⟨net, hnetSubset, hnetFinite, hcover⟩ :=
    hcompact.finite_cover_balls hradius
  have hpreimageSet := hpreimageNonempty
  obtain ⟨preimagePoint, hpreimagePoint⟩ := hpreimageNonempty
  obtain ⟨netPoint, hnetPoint, _⟩ := by
    simpa only [Set.mem_iUnion, exists_prop] using hcover hpreimagePoint
  letI : Fintype net := hnetFinite.fintype
  letI : Nonempty net := ⟨⟨netPoint, hnetPoint⟩⟩
  let netEquiv : net ≃ Fin (Fintype.card net) := Fintype.equivFin net
  let center : Fin (Fintype.card net) → M.Carrier sort :=
    fun i ↦ (netEquiv.symm i).1
  let centerPredicate (i : Fin (Fintype.card net)) :
      StructureDefinablePredicate L
        (fun parameterSort ↦ M.Carrier parameterSort)
        (Context.singleton sort) M.toPrestructure (fun _ value ↦ value) :=
    StructureDefinablePredicate.ofFormula
      (ParameterizedFormula.pointDistanceParameter (center i))
  let netPredicate :=
    StructureDefinablePredicate.finiteInf centerPredicate
  let mesh : ℝ := radius / (L.metricBound sort : ℝ)
  have hboundPositive : 0 < (L.metricBound sort : ℝ) := by
    exact_mod_cast L.metricBound_pos sort
  have huniform (sourcePoint : M.Carrier sort) :
      dist (sourcePredicate
          (M.toPrestructure.singletonAssignment sort sourcePoint))
        (netPredicate
          (M.toPrestructure.singletonAssignment sort sourcePoint)) ≤ mesh := by
    obtain ⟨nearest, hnearestMem, hnearest⟩ :=
      hcompact.exists_infDist_eq_dist hpreimageSet sourcePoint
    obtain ⟨nearby, hnearbyNet, hnearbyClose⟩ := by
      simpa only [Set.mem_iUnion, exists_prop] using hcover hnearestMem
    let nearbyName : net := ⟨nearby, hnearbyNet⟩
    let index : Fin (Fintype.card net) := netEquiv nearbyName
    have hcenter : center index = nearby := by
      change (netEquiv.symm (netEquiv nearbyName)).1 = nearby
      rw [netEquiv.symm_apply_apply]
    have hsourceLeNet : sourcePredicate
        (M.toPrestructure.singletonAssignment sort sourcePoint) ≤
          netPredicate (M.toPrestructure.singletonAssignment sort sourcePoint) := by
      rw [hsourceDistance]
      change normalizedSetDistance M.toPrestructure sort
          (embedding sort ⁻¹' set) sourcePoint ≤
        Finset.univ.inf fun i ↦
          normalizedDistance M.toPrestructure sort sourcePoint (center i)
      apply Finset.le_inf
      intro i _
      exact normalizedSetDistance_le_normalizedDistance M.toPrestructure sort
        hpreimageSet sourcePoint (hnetSubset (netEquiv.symm i).2)
    have hnetLeCenter : netPredicate
        (M.toPrestructure.singletonAssignment sort sourcePoint) ≤
          normalizedDistance M.toPrestructure sort sourcePoint (center index) := by
      change (Finset.univ.inf fun i ↦
        normalizedDistance M.toPrestructure sort sourcePoint (center i)) ≤ _
      exact Finset.inf_le (Finset.mem_univ index)
    have hcenterBound :
        (normalizedDistance M.toPrestructure sort sourcePoint (center index) : ℝ) ≤
          (sourcePredicate
            (M.toPrestructure.singletonAssignment sort sourcePoint) : ℝ) + mesh := by
      rw [hsourceDistance]
      simp only [Prestructure.singletonAssignment_zero]
      rw [hcenter]
      rw [normalizedSetDistance_coe_of_nonempty M.toPrestructure sort
        hpreimageSet]
      simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
      rw [hnearest]
      dsimp only [mesh]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hboundPositive.le
      have hnearbyDist : dist nearest nearby ≤ radius := by
        have hnearbyDistLt : dist nearest nearby < radius := by
          simpa only [Metric.mem_ball] using hnearbyClose
        exact hnearbyDistLt.le
      exact (dist_triangle sourcePoint nearest nearby).trans
        (by simpa only [add_comm] using
          add_le_add_left hnearbyDist (dist sourcePoint nearest))
    change |(sourcePredicate
        (M.toPrestructure.singletonAssignment sort sourcePoint) : ℝ) -
      (netPredicate
        (M.toPrestructure.singletonAssignment sort sourcePoint) : ℝ)| ≤ mesh
    rw [abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hsourceLeNet))]
    have hnetUpper := (Subtype.coe_le_coe.mpr hnetLeCenter).trans hcenterBound
    linarith
  let targetCenterPredicate (i : Fin (Fintype.card net)) :
      StructureDefinablePredicate L
        (fun parameterSort ↦ M.Carrier parameterSort)
        (Context.singleton sort) N.toPrestructure
        (fun parameterSort value ↦ embedding parameterSort value) :=
    StructureDefinablePredicate.ofFormula
      (ParameterizedFormula.pointDistanceParameter (center i))
  let targetNetPredicate :=
    StructureDefinablePredicate.finiteInf targetCenterPredicate
  have htargetNetExtension : targetNetPredicate = netPredicate.extend embedding := by
    apply StructureDefinablePredicate.extend_unique netPredicate embedding
    intro sourceTuple
    change (Finset.univ.inf fun i ↦
        normalizedDistance N.toPrestructure sort
          (embedding sort (sourceTuple 0)) (embedding sort (center i))) =
      Finset.univ.inf fun i ↦
        normalizedDistance M.toPrestructure sort (sourceTuple 0) (center i)
    congr 1
    funext i
    exact (normalizedDistance_eq_iff_nndist_eq N.toPrestructure
      M.toPrestructure sort _ _ _ _).2
        ((embedding.toEmbedding.isometry sort).nndist_eq _ _)
  let pointTuple := N.toPrestructure.singletonAssignment sort point
  have hextendBound := StructureDefinablePredicate.dist_extend_le
    sourcePredicate netPredicate embedding (fun sourceTuple ↦ by
      have htuple : sourceTuple =
          M.toPrestructure.singletonAssignment sort (sourceTuple 0) := by
        funext i
        fin_cases i
        rfl
      rw [htuple]
      exact huniform (sourceTuple 0)) pointTuple
  have htargetZero : targetPredicate pointTuple = trueValue := by
    rw [htargetDistance]
    exact (normalizedSetDistance_eq_trueValue_iff_mem
      N.toPrestructure sort hnonempty hclosed point).2 hpoint
  have hnetSmall : (targetNetPredicate pointTuple : ℝ) ≤ mesh := by
    rw [htargetNetExtension]
    rw [← htargetExtension] at hextendBound
    rw [htargetZero] at hextendBound
    change dist (0 : ℝ) (netPredicate.extend embedding pointTuple : ℝ) ≤ mesh
      at hextendBound
    simpa only [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (netPredicate.extend embedding pointTuple).2.1]
      using hextendBound
  have hunivNonempty : (Finset.univ :
      Finset (Fin (Fintype.card net))).Nonempty :=
    ⟨netEquiv ⟨netPoint, hnetPoint⟩, Finset.mem_univ _⟩
  obtain ⟨index, _, hindex⟩ := Finset.exists_mem_eq_inf
    (Finset.univ : Finset (Fin (Fintype.card net))) hunivNonempty
      (fun i ↦ normalizedDistance N.toPrestructure sort point
        (embedding sort (center i)))
  have hnetEvaluation : targetNetPredicate pointTuple =
      Finset.univ.inf fun i ↦ normalizedDistance N.toPrestructure sort point
        (embedding sort (center i)) := by
    rfl
  have hcenterSmall :
      (normalizedDistance N.toPrestructure sort point
        (embedding sort (center index)) : ℝ) ≤ mesh := by
    rw [← hindex, ← hnetEvaluation]
    exact hnetSmall
  have hcenterDistance : dist point (embedding sort (center index)) ≤ radius := by
    change dist point (embedding sort (center index)) /
        (L.metricBound sort : ℝ) ≤
      radius / (L.metricBound sort : ℝ) at hcenterSmall
    exact (div_le_div_iff_of_pos_right hboundPositive).mp hcenterSmall
  refine ⟨embedding sort (center index), Set.mem_range_self _, ?_⟩
  exact hcenterDistance.trans_lt (by dsimp only [radius]; linarith)

/-- A complete source sort has compact preimages of ambient compact sets
under an elementary embedding. -/
theorem ElementaryEmbedding.isCompact_preimage_of_complete
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (sort : L.SortType) [CompleteSpace (M.Carrier sort)]
    {set : Set (N.Carrier sort)} (hcompact : IsCompact set) :
    IsCompact (embedding sort ⁻¹' set) := by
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
  exact (embedding.toEmbedding.isometry sort).isClosedEmbedding
    |>.isCompact_preimage hcompact

/-- Algebraicity of an embedded source point reflects to the complete source
sort.  This is the difficult inclusion in BBHU Proposition 10.5. -/
theorem ElementaryEmbedding.mem_algebraicClosure_of_map_mem
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    [CompleteSpace (M.Carrier sort)] (point : M.Carrier sort)
    (hpoint : embedding sort point ∈
      algebraicClosure N (embedding.parameterImage A) sort) :
    point ∈ algebraicClosure M A sort := by
  obtain ⟨set, hcompact, hpointSet, hdefinable⟩ := hpoint
  have hnonempty : set.Nonempty := ⟨embedding sort point, hpointSet⟩
  refine ⟨embedding sort ⁻¹' set,
    embedding.isCompact_preimage_of_complete sort hcompact, hpointSet, ?_⟩
  exact hdefinable.preimage_of_compact_elementaryEmbedding
    embedding hcompact hnonempty

end

end ContinuousLogic
