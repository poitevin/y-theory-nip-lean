import ContinuousLogic.Types.DefinableSetElementaryExtension

/-!
# The BBHU distance-predicate criterion

This module proves the normalized one-sort form of BBHU Proposition 9.12 and
shows that canonical extension preserves genuine set-distance predicates.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set

universe u v w x y z

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

theorem extend_distancePredicateWitness
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    (predicate.extend embedding).distancePredicateWitness =
      predicate.distancePredicateWitness.extend embedding := by
  apply StructureDefinablePredicate.extend_unique
    predicate.distancePredicateWitness embedding
  intro tuple
  have htuple : tuple = Fin.cons (tuple 0)
      (M.singletonAssignment sort (tuple 1)) := by
    funext i
    fin_cases i <;> rfl
  have hmap : embedding.toEmbedding.mapAssignment
      (Fin.cons (tuple 0) (M.singletonAssignment sort (tuple 1))) =
        Fin.cons (embedding sort (tuple 0))
          (N.singletonAssignment sort (embedding sort (tuple 1))) := by
    funext i
    fin_cases i <;> rfl
  have hsingleton (point : M.Carrier sort) :
      N.singletonAssignment sort (embedding sort point) =
        embedding.toEmbedding.mapAssignment
          (M.singletonAssignment sort point) := by
    funext i
    fin_cases i
    rfl
  rw [htuple, hmap,
    distancePredicateWitness_apply, distancePredicateWitness_apply,
    hsingleton, extend_mapAssignment, hsingleton, extend_mapAssignment]
  simp only [Prestructure.singletonAssignment_zero]
  have hnormalized : normalizedDistance N sort
      (embedding sort (tuple 0)) (embedding sort (tuple 1)) =
        normalizedDistance M sort (tuple 0) (tuple 1) :=
    (normalizedDistance_eq_iff_nndist_eq N M sort _ _ _ _).2
      ((embedding.toEmbedding.isometry sort).nndist_eq _ _)
  have hmapOne : embedding.toEmbedding.mapAssignment
      (M.singletonAssignment sort (tuple 1)) 0 =
        embedding sort (tuple 1) := rfl
  rw [hmapOne, hnormalized]

theorem extend_distancePredicateWitnessInf
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    (predicate.extend embedding).distancePredicateWitnessInf =
      predicate.distancePredicateWitnessInf.extend embedding := by
  rw [distancePredicateWitnessInf, distancePredicateWitnessInf,
    extend_iInf, extend_distancePredicateWitness]

/-- `E1` for a genuine source distance predicate is preserved by canonical
extension. -/
theorem extend_distancePredicateWitnessInf_eq_trueValue_of_setDistance
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (set : Set (M.Carrier sort)) (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance M sort set (tuple 0))
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : N.Assignment (Context.singleton sort)) :
    (predicate.extend embedding).distancePredicateWitnessInf tuple =
      trueValue := by
  let sourceTrue : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter :=
    .ofFormula (ParameterizedFormula.constant trueValue)
  let targetTrue : StructureDefinablePredicate L Parameters
      (Context.singleton sort) N
      (fun parameterSort name ↦ embedding parameterSort
        (parameter parameterSort name)) :=
    .ofFormula (ParameterizedFormula.constant trueValue)
  have hsource : predicate.distancePredicateWitnessInf = sourceTrue := by
    apply StructureDefinablePredicate.ext
    funext sourceTuple
    exact predicate.distancePredicateWitnessInf_eq_trueValue_of_setDistance
      set hnonempty hpredicate sourceTuple
  have htarget : targetTrue = sourceTrue.extend embedding := by
    apply StructureDefinablePredicate.extend_unique sourceTrue embedding
    intro sourceTuple
    rfl
  rw [extend_distancePredicateWitnessInf, hsource, ← htarget]
  rfl

/-- Distance between the values of a singleton predicate at the two entries
of a same-sort pair. -/
noncomputable def pairValueDistance {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter) :
    StructureDefinablePredicate L Parameters
      (Context.cons sort (Context.singleton sort)) M parameter :=
  let headValue := predicate.reindexVariables
    (Context.Renaming.singletonToHead
      (domain := Context.singleton sort) sort)
  let tailValue := predicate.reindexVariables
    (Context.Renaming.weaken sort)
  StructureDefinablePredicate.applyConnective
    Connective.truthValueDistance ![headValue, tailValue]

@[simp]
theorem pairValueDistance_apply {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (tuple : M.Assignment
      (Context.cons sort (Context.singleton sort))) :
    predicate.pairValueDistance tuple =
      TruthValue.metricDistance
        (predicate (M.singletonAssignment sort (tuple 0)))
        (predicate (M.singletonAssignment sort (tuple 1))) := by
  unfold pairValueDistance
  dsimp only [StructureDefinablePredicate.applyConnective,
    StructureDefinablePredicate.reindexVariables,
    Connective.truthValueDistance_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Context.Renaming.pullAssignment_singletonToHead]
  congr 2
  funext i
  fin_cases i
  rfl

theorem extend_pairValueDistance {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    (predicate.extend embedding).pairValueDistance =
      predicate.pairValueDistance.extend embedding := by
  apply StructureDefinablePredicate.extend_unique
    predicate.pairValueDistance embedding
  intro tuple
  have htuple : tuple = Fin.cons (tuple 0)
      (M.singletonAssignment sort (tuple 1)) := by
    funext i
    fin_cases i <;> rfl
  have hmap : embedding.toEmbedding.mapAssignment
      (Fin.cons (tuple 0) (M.singletonAssignment sort (tuple 1))) =
        Fin.cons (embedding sort (tuple 0))
          (N.singletonAssignment sort (embedding sort (tuple 1))) := by
    funext i
    fin_cases i <;> rfl
  have hsingleton (point : M.Carrier sort) :
      N.singletonAssignment sort (embedding sort point) =
        embedding.toEmbedding.mapAssignment
          (M.singletonAssignment sort point) := by
    funext i
    fin_cases i
    rfl
  rw [htuple, hmap,
    pairValueDistance_apply, pairValueDistance_apply]
  change TruthValue.metricDistance
      (predicate.extend embedding
        (N.singletonAssignment sort (embedding sort (tuple 0))))
      (predicate.extend embedding
        (N.singletonAssignment sort (embedding sort (tuple 1)))) =
    TruthValue.metricDistance
      (predicate (M.singletonAssignment sort (tuple 0)))
      (predicate (M.singletonAssignment sort (tuple 1)))
  rw [hsingleton, extend_mapAssignment, hsingleton, extend_mapAssignment]

/-- Canonical extension of a genuine set-distance predicate remains
normalized one-Lipschitz. -/
theorem extend_lipschitz_of_setDistance
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter)
    (set : Set (M.Carrier sort)) (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance M sort set (tuple 0))
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (first second : N.Carrier sort) :
    dist
        (predicate.extend embedding (N.singletonAssignment sort first))
        (predicate.extend embedding (N.singletonAssignment sort second)) ≤
      normalizedDistance N sort first second := by
  let pairDomain := Context.cons sort (Context.singleton sort)
  let sourceMetric : StructureDefinablePredicate L Parameters pairDomain M
      parameter :=
    .ofFormula (ParameterizedFormula.twoPointDistance
      (Parameters := Parameters))
  let targetMetric : StructureDefinablePredicate L Parameters pairDomain N
      (fun parameterSort name ↦ embedding parameterSort
        (parameter parameterSort name)) :=
    .ofFormula (ParameterizedFormula.twoPointDistance
      (Parameters := Parameters))
  have hsourceLe (tuple : M.Assignment pairDomain) :
      predicate.pairValueDistance tuple ≤ sourceMetric tuple := by
    rw [pairValueDistance_apply]
    change dist
        (predicate (M.singletonAssignment sort (tuple 0)))
        (predicate (M.singletonAssignment sort (tuple 1))) ≤
      normalizedDistance M sort (tuple 0) (tuple 1)
    rw [congrFun hpredicate (M.singletonAssignment sort (tuple 0)),
      congrFun hpredicate (M.singletonAssignment sort (tuple 1))]
    change |(normalizedSetDistance M sort set (tuple 0) : ℝ) -
        (normalizedSetDistance M sort set (tuple 1) : ℝ)| ≤
      (normalizedDistance M sort (tuple 0) (tuple 1) : ℝ)
    apply abs_le.2
    constructor
    · have htriangle := normalizedSetDistance_le_add_normalizedDistance
          M sort hnonempty (tuple 1) (tuple 0)
      have hsymm : normalizedDistance M sort (tuple 1) (tuple 0) =
          normalizedDistance M sort (tuple 0) (tuple 1) := by
        apply Subtype.ext
        simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist,
          dist_comm]
      rw [hsymm] at htriangle
      linarith
    · have htriangle := normalizedSetDistance_le_add_normalizedDistance
          M sort hnonempty (tuple 0) (tuple 1)
      linarith
  have htargetMetric : targetMetric = sourceMetric.extend embedding := by
    apply StructureDefinablePredicate.extend_unique sourceMetric embedding
    intro tuple
    change normalizedDistance N sort
        (embedding sort (tuple 0)) (embedding sort (tuple 1)) =
      normalizedDistance M sort (tuple 0) (tuple 1)
    exact (normalizedDistance_eq_iff_nndist_eq N M sort _ _ _ _).2
      ((embedding.toEmbedding.isometry sort).nndist_eq _ _)
  let tuple : N.Assignment pairDomain :=
    Fin.cons first (N.singletonAssignment sort second)
  have hle := extend_le
    predicate.pairValueDistance sourceMetric embedding hsourceLe tuple
  rw [← extend_pairValueDistance predicate embedding,
    ← htargetMetric] at hle
  rw [pairValueDistance_apply] at hle
  change dist
      (predicate.extend embedding (N.singletonAssignment sort (tuple 0)))
      (predicate.extend embedding (N.singletonAssignment sort (tuple 1))) ≤
    normalizedDistance N sort (tuple 0) (tuple 1) at hle
  change dist
      (predicate.extend embedding (N.singletonAssignment sort first))
      (predicate.extend embedding (N.singletonAssignment sort second)) ≤
    normalizedDistance N sort first second at hle
  exact hle

/-- BBHU Theorem 9.12 in the normalized one-sort form needed by 10.5.  `E1`
is expressed by the witness infimum; the second hypothesis is the
one-Lipschitz consequence of `E2` actually used in the proof. -/
theorem eq_normalizedSetDistance_sortZeroSet
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {sort : L.SortType}
    [CompleteSpace (M.Carrier sort)]
    {Parameters : L.SortType → Type z}
    {parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M.toPrestructure parameter)
    (hwitness : ∀ tuple,
      predicate.distancePredicateWitnessInf tuple = trueValue)
    (hlipschitz : ∀ first second : M.Carrier sort,
      dist
        (predicate (M.toPrestructure.singletonAssignment sort first))
        (predicate (M.toPrestructure.singletonAssignment sort second)) ≤
          normalizedDistance M.toPrestructure sort first second)
    (tuple : M.toPrestructure.Assignment (Context.singleton sort)) :
    predicate tuple = normalizedSetDistance M.toPrestructure sort
      predicate.sortZeroSet (tuple 0) := by
  letI : T0Space (M.Carrier sort) :=
    ⟨fun {_ _} h ↦ M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (M.Carrier sort) :=
    MetricSpace.ofT0PseudoMetricSpace (M.Carrier sort)
  let pointPredicate : M.Carrier sort → TruthValue := fun point ↦
    predicate (M.toPrestructure.singletonAssignment sort point)
  have hexistsWitness (point : M.Carrier sort) {ε : ℝ} (hε : 0 < ε) :
      ∃ next : M.Carrier sort,
        (pointPredicate next : ℝ) < ε ∧
        dist (pointPredicate point)
          (normalizedDistance M.toPrestructure sort next point) < ε := by
    let pointTuple := M.toPrestructure.singletonAssignment sort point
    obtain ⟨next, hnext⟩ := exists_lt_iInf_add
      (fun next : M.Carrier sort ↦
        predicate.distancePredicateWitness (Fin.cons next pointTuple)) ε hε
    have hinfReal :
        (↑(predicate.distancePredicateWitnessInf pointTuple) : ℝ) = 0 := by
      rw [hwitness]
      rfl
    change (predicate.distancePredicateWitness
        (Fin.cons next pointTuple) : ℝ) <
      (↑(predicate.distancePredicateWitnessInf pointTuple) : ℝ) + ε at hnext
    rw [hinfReal, zero_add, distancePredicateWitness_apply] at hnext
    change max (pointPredicate next : ℝ)
      (dist (pointPredicate point)
        (normalizedDistance M.toPrestructure sort next point)) < ε at hnext
    exact ⟨next, (le_max_left _ _).trans_lt hnext,
      (le_max_right _ _).trans_lt hnext⟩
  have hclose : ∀ (initial : M.Carrier sort) {ε : ℝ}, 0 < ε →
      ∃ limit : M.Carrier sort,
        limit ∈ predicate.sortZeroSet ∧
        (normalizedDistance M.toPrestructure sort initial limit : ℝ) <
          (pointPredicate initial : ℝ) + ε := by
    intro initial ε hε
    let scale : ℝ := ε / 8
    have hscale : 0 < scale := by dsimp only [scale]; positivity
    let error : ℕ → ℝ := fun n ↦ scale / 2 ^ n
    have herrorPos (n : ℕ) : 0 < error n := by
      dsimp only [error]
      positivity
    let next : ℕ → M.Carrier sort → M.Carrier sort := fun n point ↦
      Classical.choose (hexistsWitness point (herrorPos n))
    have hnext (n : ℕ) (point : M.Carrier sort) :
        (pointPredicate (next n point) : ℝ) < error n ∧
        dist (pointPredicate point)
          (normalizedDistance M.toPrestructure sort (next n point) point) <
            error n :=
      Classical.choose_spec (hexistsWitness point (herrorPos n))
    let sequence : ℕ → M.Carrier sort := fun n ↦
      Nat.recOn n initial (fun n point ↦ next n point)
    have hsequence_zero : sequence 0 = initial := rfl
    have hsequence_succ (n : ℕ) : sequence (n + 1) = next n (sequence n) := by
      simp only [sequence]
    have hsmall (n : ℕ) :
        (pointPredicate (sequence (n + 1)) : ℝ) < error n := by
      rw [hsequence_succ]
      exact (hnext n (sequence n)).1
    have hnormalizedStep (n : ℕ) :
        (normalizedDistance M.toPrestructure sort
          (sequence (n + 1)) (sequence n) : ℝ) <
          (pointPredicate (sequence n) : ℝ) + error n := by
      have hdist := (hnext n (sequence n)).2
      rw [hsequence_succ]
      change |(pointPredicate (sequence n) : ℝ) -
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
            (pointPredicate (sequence (n + 1)) : ℝ) + error (n + 1) := by
        simpa only [Nat.add_assoc, one_add_one_eq_two] using hnormalized
      change dist (sequence (n + 2)) (sequence (n + 1)) /
          (L.metricBound sort : ℝ) <
        (pointPredicate (sequence (n + 1)) : ℝ) + error (n + 1)
        at hnormalized'
      have hbound : 0 < (L.metricBound sort : ℝ) := by
        exact_mod_cast L.metricBound_pos sort
      have hstepStrict : dist (sequence (n + 1)) (sequence (n + 2)) <
          (L.metricBound sort : ℝ) * (error n + error (n + 1)) := by
        rw [div_lt_iff₀ hbound] at hnormalized'
        calc
          dist (sequence (n + 1)) (sequence (n + 2)) <
              (L.metricBound sort : ℝ) *
                ((pointPredicate (sequence (n + 1)) : ℝ) + error (n + 1)) :=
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
        3 * (L.metricBound sort : ℝ) * scale :=
      dist_le_of_le_geometric_two_of_tendsto₀ htailStep hlimit
    have herrorTendsto : Tendsto error atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop
          (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa only [error, div_eq_mul_inv, inv_pow, mul_zero] using
        (tendsto_const_nhds.mul hpow : Tendsto
          (fun n : ℕ ↦ scale * ((2 : ℝ)⁻¹) ^ n) atTop (nhds (scale * 0)))
    have hpointTendsto : Tendsto
        (fun n ↦ (pointPredicate (sequence (n + 1)) : ℝ)) atTop
        (nhds 0) := by
      apply squeeze_zero
        (fun n ↦ (pointPredicate (sequence (n + 1))).2.1)
        (fun n ↦ (hsmall n).le)
      exact herrorTendsto
    have hpointContinuous : Continuous pointPredicate := by
      apply predicate.uniformContinuous.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i
      exact continuous_id
    have hpointLimit : Tendsto
        (fun n ↦ (pointPredicate (sequence (n + 1)) : ℝ)) atTop
        (nhds (pointPredicate limit : ℝ)) := by
      exact continuous_subtype_val.continuousAt.tendsto.comp
        (hpointContinuous.continuousAt.tendsto.comp hlimit)
    have hlimitZeroReal : (pointPredicate limit : ℝ) = 0 :=
      tendsto_nhds_unique hpointLimit hpointTendsto
    have hlimitZero : pointPredicate limit = trueValue := by
      apply Subtype.ext
      exact hlimitZeroReal
    have hlimitSet : limit ∈ predicate.sortZeroSet := hlimitZero
    have hinitialStep :
        (normalizedDistance M.toPrestructure sort initial (sequence 1) : ℝ) <
          (pointPredicate initial : ℝ) + scale := by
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
      _ < (pointPredicate initial : ℝ) + scale + 3 * scale :=
        add_lt_add_of_lt_of_le hinitialStep htailNormalized
      _ < (pointPredicate initial : ℝ) + ε := by
        dsimp only [scale]
        linarith
  obtain ⟨zero, hzero, _⟩ := hclose (tuple 0) zero_lt_one
  have hnonempty : predicate.sortZeroSet.Nonempty := ⟨zero, hzero⟩
  have htuple : tuple =
      M.toPrestructure.singletonAssignment sort (tuple 0) := by
    funext i
    fin_cases i
    rfl
  have hpvalue : predicate tuple = pointPredicate (tuple 0) := by
    change predicate tuple =
      predicate (M.toPrestructure.singletonAssignment sort (tuple 0))
    exact congrArg predicate.toFun htuple
  apply Subtype.ext
  apply le_antisymm
  · rw [hpvalue]
    change (pointPredicate (tuple 0) : ℝ) ≤
      (normalizedSetDistance M.toPrestructure sort predicate.sortZeroSet
        (tuple 0) : ℝ)
    rw [normalizedSetDistance_coe_of_nonempty M.toPrestructure sort hnonempty]
    have hbound : 0 < (L.metricBound sort : ℝ) := by
      exact_mod_cast L.metricBound_pos sort
    rw [le_div_iff₀ hbound]
    rw [Metric.le_infDist hnonempty]
    intro point hpoint
    have hpointZero : pointPredicate point = trueValue := hpoint
    have hlip := hlipschitz (tuple 0) point
    change dist (predicate (M.toPrestructure.singletonAssignment sort (tuple 0)))
        (pointPredicate point) ≤
      normalizedDistance M.toPrestructure sort (tuple 0) point at hlip
    rw [hpointZero] at hlip
    change |(pointPredicate (tuple 0) : ℝ) - 0| ≤
      dist (tuple 0) point / (L.metricBound sort : ℝ) at hlip
    rw [sub_zero, abs_of_nonneg (pointPredicate (tuple 0)).2.1] at hlip
    exact (le_div_iff₀ hbound).mp hlip
  · rw [hpvalue]
    change (normalizedSetDistance M.toPrestructure sort
        predicate.sortZeroSet (tuple 0) : ℝ) ≤ (pointPredicate (tuple 0) : ℝ)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨point, hpoint, hpointClose⟩ := hclose (tuple 0) hε
    exact (normalizedSetDistance_le_normalizedDistance M.toPrestructure sort
      hnonempty (tuple 0) hpoint).trans hpointClose.le

/-- The canonical extension of a genuine source distance predicate is the
distance to its ambient zero set.  This is the BBHU Proposition 9.12 input
used in the forward half of Proposition 10.5. -/
theorem extend_eq_normalizedSetDistance_sortZeroSet
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    {sort : L.SortType} [CompleteSpace (N.Carrier sort)]
    {Parameters : L.SortType → Type z}
    {parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M.toPrestructure parameter)
    (set : Set (M.Carrier sort)) (hnonempty : set.Nonempty)
    (hpredicate : predicate.toFun = fun tuple ↦
      normalizedSetDistance M.toPrestructure sort set (tuple 0))
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (tuple : N.toPrestructure.Assignment (Context.singleton sort)) :
    predicate.extend embedding tuple =
      normalizedSetDistance N.toPrestructure sort
        (predicate.extend embedding).sortZeroSet (tuple 0) := by
  apply eq_normalizedSetDistance_sortZeroSet
  · intro targetTuple
    exact
      extend_distancePredicateWitnessInf_eq_trueValue_of_setDistance
        predicate set hnonempty hpredicate embedding targetTuple
  · exact extend_lipschitz_of_setDistance
      predicate set hnonempty hpredicate embedding

end StructureDefinablePredicate

end

end ContinuousLogic
