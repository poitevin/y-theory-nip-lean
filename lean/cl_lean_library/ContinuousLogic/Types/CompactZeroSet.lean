import ContinuousLogic.Types.CountableZeroSets
import ContinuousLogic.Types.CountableSupport
import ContinuousLogic.Types.DefinableClosure

/-!
# Compact zero sets in saturated structures

This module develops the first compact-zero-set saturation bridge from BBHU,
Proposition 10.6.  Reciprocal formula conditions turn countably many
approximations of a definable predicate into an exact zero, while a finite
metric net for a compact zero set forces that zero to be close to one of its
named points.
-/

namespace ContinuousLogic

noncomputable section

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- A formula approximation whose error is half the reciprocal threshold at
the displayed index. -/
def zeroApproximationFormula
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) : ParameterizedFormula L Parameters domain :=
  supportApproximationFormula predicate (2 * n + 1)

/-- The reciprocal upper condition on the selected zero approximation. -/
def zeroApproximationCondition
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) : ParameterizedFormulaCondition L Parameters domain :=
  let formula := zeroApproximationFormula predicate n
  formula.condition (.upper formula.formula
    (FormulaCondition.reciprocalThreshold n))

theorem zeroApproximationCondition_satisfiedBy_of_lt
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) (tuple : M.Assignment domain)
    (hvalue : (predicate tuple : ℝ) < 1 / (2 * (n + 1 : ℝ))) :
    (zeroApproximationCondition predicate n).SatisfiedBy M parameter tuple := by
  have hclose := supportApproximationFormula_close predicate (2 * n + 1) tuple
  have hformula :
      ((supportApproximationFormula predicate (2 * n + 1)).value
          M parameter tuple : ℝ) <
        (predicate tuple : ℝ) + 1 / (2 * (n + 1 : ℝ)) := by
    have hdist : dist
        ((supportApproximationFormula predicate (2 * n + 1)).value
          M parameter tuple) (predicate tuple) <
          1 / (2 * (n + 1 : ℝ)) := by
      convert hclose using 1
      unfold supportApproximationError
      congr 2
      push_cast
      ring
    change |((supportApproximationFormula predicate (2 * n + 1)).value
      M parameter tuple : ℝ) - (predicate tuple : ℝ)| <
        1 / (2 * (n + 1 : ℝ)) at hdist
    linarith [le_abs_self
      (((supportApproximationFormula predicate (2 * n + 1)).value
        M parameter tuple : ℝ) - (predicate tuple : ℝ))]
  have hfinal :
    ((supportApproximationFormula predicate (2 * n + 1)).value
        M parameter tuple : ℝ) <
        1 / (n + 1 : ℝ) := by
    calc
      _ < (predicate tuple : ℝ) + 1 / (2 * (n + 1 : ℝ)) := hformula
      _ < 1 / (2 * (n + 1 : ℝ)) + 1 / (2 * (n + 1 : ℝ)) := by
        gcongr
      _ = 1 / (n + 1 : ℝ) := by
        field_simp
        ring
  simpa [zeroApproximationCondition, zeroApproximationFormula,
    ParameterizedFormulaCondition.SatisfiedBy,
    ParameterizedFormulaCondition.assignment, ParameterizedFormula.condition,
    ParameterizedFormula.value, ParameterizedFormula.assignment,
    FormulaCondition.SatisfiedBy, FormulaCondition.reciprocalThreshold] using
      hfinal.le

theorem eq_trueValue_of_forall_zeroApproximationCondition
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain)
    (hconditions : ∀ n,
      (zeroApproximationCondition predicate n).SatisfiedBy M parameter tuple) :
    predicate tuple = trueValue := by
  apply Subtype.ext
  apply le_antisymm
  · by_contra hnot
    have hpositive : 0 < (predicate tuple : ℝ) := lt_of_not_ge hnot
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (show 0 < 2 * (predicate tuple : ℝ) / 3 by positivity)
    have hcondition := hconditions n
    have hclose := supportApproximationFormula_close predicate (2 * n + 1) tuple
    have hcondition' : ((supportApproximationFormula predicate (2 * n + 1)).value
        M parameter tuple : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      simpa [zeroApproximationCondition, zeroApproximationFormula,
        ParameterizedFormulaCondition.SatisfiedBy,
        ParameterizedFormulaCondition.assignment, ParameterizedFormula.condition,
        ParameterizedFormula.value, ParameterizedFormula.assignment,
        FormulaCondition.SatisfiedBy, FormulaCondition.reciprocalThreshold] using
          hcondition
    have herror :
        1 / (2 * (n + 1 : ℝ)) =
          supportApproximationError (2 * n + 1) := by
      unfold supportApproximationError
      congr 2
      push_cast
      ring
    have hlower : (predicate tuple : ℝ) <
        3 / (2 * (n + 1 : ℝ)) := by
      rw [← herror] at hclose
      change |((supportApproximationFormula predicate (2 * n + 1)).value
        M parameter tuple : ℝ) - (predicate tuple : ℝ)| <
          1 / (2 * (n + 1 : ℝ)) at hclose
      have hdifference := neg_le_abs
        (((supportApproximationFormula predicate (2 * n + 1)).value
          M parameter tuple : ℝ) - (predicate tuple : ℝ))
      have hsum : 1 / (n + 1 : ℝ) + 1 / (2 * (n + 1 : ℝ)) =
          3 / (2 * (n + 1 : ℝ)) := by
        field_simp
        ring
      rw [← hsum]
      linarith
    have hreverse : 3 / (2 * (n + 1 : ℝ)) <
        (predicate tuple : ℝ) := by
      calc
        3 / (2 * (n + 1 : ℝ)) =
            (3 / 2 : ℝ) * (1 / (n + 1 : ℝ)) := by
              field_simp
        _ < (3 / 2 : ℝ) * (2 * (predicate tuple : ℝ) / 3) := by
          exact mul_lt_mul_of_pos_left hn (by norm_num)
        _ = (predicate tuple : ℝ) := by ring
    exact (lt_asymm hlower hreverse).elim
  · exact (predicate tuple).2.1

end StructureDefinablePredicate

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}

/-- The condition that the normalized distance to a named point is bounded
below by a rational truth value. -/
def pointDistanceLowerCondition {sort : L.SortType}
    (name : Parameters sort) (threshold : RationalTruthValue) :
    ParameterizedFormulaCondition L Parameters (Context.singleton sort) :=
  let formula := pointDistanceParameter name
  formula.condition (.lower formula.formula threshold)

@[simp]
theorem pointDistanceLowerCondition_satisfiedBy_iff
    {sort : L.SortType} (name : Parameters sort)
    (threshold : RationalTruthValue)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort)
    (tuple : M.Assignment (Context.singleton sort)) :
    (pointDistanceLowerCondition name threshold).SatisfiedBy M parameter tuple ↔
      ((threshold : ℚ) : ℝ) ≤
        (normalizedDistance M sort (tuple 0) (parameter sort name) : ℝ) := by
  rfl

end ParameterizedFormula

/-- The zero set of a one-variable structure definable predicate, viewed in
the carrier of its sort. -/
def StructureDefinablePredicate.sortZeroSet
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Prestructure.{u, v, w, x} L}
    {parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort}
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M parameter) : Set (M.Carrier sort) :=
  {value | predicate (M.singletonAssignment sort value) = trueValue}

/-- Normalized distance to a nonempty set is bounded by normalized distance
to each member. -/
theorem normalizedSetDistance_le_normalizedDistance
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    {set : Set (M.Carrier sort)} (hset : set.Nonempty)
    (value : M.Carrier sort) {point : M.Carrier sort} (hpoint : point ∈ set) :
    (normalizedSetDistance M sort set value : ℝ) ≤
      (normalizedDistance M sort value point : ℝ) := by
  simp only [normalizedSetDistance, hset, normalizedDistance_coe]
  exact div_le_div_of_nonneg_right
    (Metric.infDist_le_dist_of_mem hpoint) (by positivity)

/-- In an `aleph_1`-saturated structure, small values of a definable
predicate with nonempty compact zero set force proximity to that zero set. -/
theorem StructureDefinablePredicate.exists_smallValue_forces_close_to_compactZeroSet
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Structure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M.toPrestructure)
    {parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort}
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M.toPrestructure parameter)
    (hcompact : IsCompact predicate.sortZeroSet)
    (hnonempty : predicate.sortZeroSet.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ value : M.Carrier sort,
      (predicate (M.toPrestructure.singletonAssignment sort value) : ℝ) < δ →
      (normalizedSetDistance M.toPrestructure sort predicate.sortZeroSet value : ℝ) < ε := by
  by_contra hfailure
  push Not at hfailure
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  obtain ⟨q, hqpos, hqη⟩ := exists_rat_btwn hη
  have hqone : (q : ℝ) ≤ 1 := by
    exact (hqη.trans_le (min_le_right _ _) |>.trans_le (by norm_num)).le
  let threshold : RationalTruthValue := ⟨q, by
    constructor
    · exact_mod_cast hqpos.le
    · exact_mod_cast hqone⟩
  have hradius : 0 < (L.metricBound sort : ℝ) * (q : ℝ) := by
    exact mul_pos (by exact_mod_cast L.metricBound_pos sort) hqpos
  obtain ⟨net, hnet_subset, hnet_finite, hcover⟩ :=
    hcompact.finite_cover_balls hradius
  letI : Fintype net := hnet_finite.fintype
  let netEquiv : net ≃ Fin (Fintype.card net) := Fintype.equivFin net
  let netDomain : Context L (Fintype.card net) := fun _ ↦ sort
  let netTuple : M.toPrestructure.Assignment netDomain :=
    fun i ↦ (netEquiv.symm i).1
  obtain ⟨supportedPredicate, hsupportedPredicate⟩ :=
    predicate.isDefinablePredicateOver_countableParameterSupport
  let Support := predicate.countableParameterSupport
  letI : Countable (Σ parameterSort, Support parameterSort) :=
    predicate.countable_total_countableParameterSupport
  let LiftedSupport (parameterSort : L.SortType) :=
    ULift.{max u v w x} (Support parameterSort)
  let liftedSupportEquiv : (Σ parameterSort, LiftedSupport parameterSort) ≃
      (Σ parameterSort, Support parameterSort) :=
    Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift
  letI : Countable (Σ parameterSort, LiftedSupport parameterSort) :=
    liftedSupportEquiv.countable_iff.mpr inferInstance
  let liftedPredicate : StructureDefinablePredicate L LiftedSupport
      (Context.singleton sort) M.toPrestructure
      (fun _ name ↦ name.down.1) :=
    supportedPredicate.reindexParameters (fun _ name ↦ ULift.up name)
  let extendedParameter := extendParameterInterpretation
    (Parameters := LiftedSupport)
    (fun _ name ↦ name.down.1) netTuple
  let extendedEquiv :
      (Σ parameterSort, ExtendedParameters
        LiftedSupport netDomain parameterSort) ≃
        (Σ parameterSort, LiftedSupport parameterSort) ⊕ Fin (Fintype.card net) :=
    (Equiv.sigmaSumDistrib LiftedSupport
      (Context.Variable netDomain)).trans
        (Equiv.sumCongr (Equiv.refl _)
          (Context.sigmaVariableEquiv netDomain))
  letI : Countable (Σ parameterSort, ExtendedParameters
      LiftedSupport netDomain parameterSort) :=
    extendedEquiv.countable_iff.mpr inferInstance
  let distanceCondition (i : Fin (Fintype.card net)) :
      ParameterizedFormulaCondition L
        (ExtendedParameters LiftedSupport netDomain)
        (Context.singleton sort) :=
    ParameterizedFormula.pointDistanceLowerCondition
      (Sum.inr (Context.Variable.ofIndex i)) threshold
  let approximationCondition (n : ℕ) :
      ParameterizedFormulaCondition L
        (ExtendedParameters LiftedSupport netDomain)
        (Context.singleton sort) :=
    (liftedPredicate.zeroApproximationCondition n).reindexParameters
      (fun _ name ↦ Sum.inl name)
  let conditions (index : ℕ) :
      ParameterizedFormulaCondition L
        (ExtendedParameters LiftedSupport netDomain)
        (Context.singleton sort) :=
    if hindex : index < Fintype.card net then
      distanceCondition ⟨index, hindex⟩
    else
      approximationCondition (index - Fintype.card net)
  have hfinite : TuplePartialType.SequenceFinitelySatisfiableIn conditions
      M.toPrestructure extendedParameter := by
    intro indices
    let K := indices.sup id
    have hdelta : 0 < 1 / (2 * (K + 1 : ℝ)) := by positivity
    obtain ⟨value, hvalue, hfar⟩ := hfailure _ hdelta
    refine ⟨M.toPrestructure.singletonAssignment sort value, ?_⟩
    intro index hindex
    unfold conditions
    split_ifs with hlt
    · rw [ParameterizedFormula.pointDistanceLowerCondition_satisfiedBy_iff]
      change (q : ℝ) ≤ (normalizedDistance M.toPrestructure sort value
        (netTuple ⟨index, hlt⟩) : ℝ)
      have hnetPoint : netTuple ⟨index, hlt⟩ ∈ predicate.sortZeroSet := by
        exact hnet_subset (netEquiv.symm ⟨index, hlt⟩).2
      have hqε : (q : ℝ) < ε := by
        exact hqη.trans_le (min_le_left _ _)
          |>.trans (half_lt_self hε)
      exact hqε.le.trans (hfar.trans
        (normalizedSetDistance_le_normalizedDistance M.toPrestructure sort
          hnonempty value hnetPoint))
    · rw [ParameterizedFormulaCondition.satisfiedBy_reindexParameters]
      apply liftedPredicate.zeroApproximationCondition_satisfiedBy_of_lt
      have hsupportedValue : liftedPredicate
          (M.toPrestructure.singletonAssignment sort value) =
            predicate (M.toPrestructure.singletonAssignment sort value) := by
        exact congrFun hsupportedPredicate
          (M.toPrestructure.singletonAssignment sort value)
      rw [hsupportedValue]
      have hindexK : index ≤ K := by
        exact Finset.le_sup (f := id) hindex
      have hnK : index - Fintype.card net ≤ K :=
        (Nat.sub_le index _).trans hindexK
      exact hvalue.trans_le <| by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
  obtain ⟨tuple, htuple⟩ :=
    hsaturated.realizes_sequence extendedParameter conditions hfinite
  have hzero : liftedPredicate tuple = trueValue := by
    apply liftedPredicate.eq_trueValue_of_forall_zeroApproximationCondition
    intro n
    have hindex : ¬ Fintype.card net + n < Fintype.card net := by omega
    have hsatisfied := htuple (Fintype.card net + n)
    simp only [conditions, dif_neg hindex, Nat.add_sub_cancel_left,
      approximationCondition] at hsatisfied
    exact (ParameterizedFormulaCondition.satisfiedBy_reindexParameters
      (liftedPredicate.zeroApproximationCondition n)
      (fun _ name ↦ Sum.inl name) M.toPrestructure extendedParameter tuple).mp
        hsatisfied
  have htuple_eq : tuple = M.toPrestructure.singletonAssignment sort (tuple 0) := by
    funext i
    fin_cases i
    rfl
  have hzero_original : predicate
      (M.toPrestructure.singletonAssignment sort (tuple 0)) = trueValue := by
    rw [← htuple_eq, ← hzero]
    exact (congrFun hsupportedPredicate tuple).symm
  have htuple_mem : tuple 0 ∈ predicate.sortZeroSet := hzero_original
  obtain ⟨point, hpointNet, hpointClose⟩ := by
    simpa only [Set.mem_iUnion, exists_prop] using hcover htuple_mem
  let netPoint : net := ⟨point, hpointNet⟩
  let i : Fin (Fintype.card net) := netEquiv netPoint
  have hnetTuple : netTuple i = point := by
    change (netEquiv.symm (netEquiv netPoint)).1 = point
    rw [netEquiv.symm_apply_apply]
  have hiSatisfied := htuple i
  have hi_lt : (i : ℕ) < Fintype.card net := i.2
  simp only [conditions, dif_pos hi_lt, distanceCondition,
    ParameterizedFormula.pointDistanceLowerCondition_satisfiedBy_iff] at hiSatisfied
  change (q : ℝ) ≤
    (normalizedDistance M.toPrestructure sort (tuple 0) (netTuple i) : ℝ)
      at hiSatisfied
  have hcloseNormalized :
      (normalizedDistance M.toPrestructure sort (tuple 0) point : ℝ) < q := by
    simp only [normalizedDistance_coe, NNReal.coe_div]
    rw [div_lt_iff₀ (by exact_mod_cast L.metricBound_pos sort)]
    simpa [nndist_dist, mul_comm] using hpointClose
  rw [hnetTuple] at hiSatisfied
  exact (not_le_of_gt hcloseNormalized) hiSatisfied

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}

/-- The normalized distance between the two variables in a same-sort pair. -/
def twoPointDistance {sort : L.SortType} :
    ParameterizedFormula L Parameters
      (Context.cons sort (Context.singleton sort)) where
  formulaArity := 2
  formulaDomain := fun _ ↦ sort
  source := fun i ↦ Fin.cases
    (.variable (.ofIndex 0))
    (fun j ↦ Fin.cases (.variable (.ofIndex 1)) Fin.elim0 j) i
  formula := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))

@[simp]
theorem twoPointDistance_value
    {sort : L.SortType} (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort)
    (tuple : M.Assignment (Context.cons sort (Context.singleton sort))) :
    (twoPointDistance (Parameters := Parameters)).value M parameter tuple =
      normalizedDistance M sort (tuple 0) (tuple 1) := by
  rfl

end ParameterizedFormula

/-- Coercion formula for normalized distance to a nonempty set. -/
@[simp]
theorem normalizedSetDistance_coe_of_nonempty
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    {set : Set (M.Carrier sort)} (hset : set.Nonempty)
    (value : M.Carrier sort) :
    (normalizedSetDistance M sort set value : ℝ) =
      Metric.infDist value set / (L.metricBound sort : ℝ) := by
  simp [normalizedSetDistance, hset]

/-- The normalized distance to a nonempty set satisfies the triangle
inequality through an arbitrary intermediate point. -/
theorem normalizedSetDistance_le_add_normalizedDistance
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    {set : Set (M.Carrier sort)} (hset : set.Nonempty)
    (first second : M.Carrier sort) :
    (normalizedSetDistance M sort set first : ℝ) ≤
      (normalizedSetDistance M sort set second : ℝ) +
        (normalizedDistance M sort first second : ℝ) := by
  rw [normalizedSetDistance_coe_of_nonempty M sort hset,
    normalizedSetDistance_coe_of_nonempty M sort hset]
  simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    Metric.infDist_le_infDist_add_dist (by positivity)

/-- In an `aleph_1`-saturated structure, the normalized distance to a
nonempty compact zero set of a definable predicate is itself definable. -/
noncomputable def StructureDefinablePredicate.normalizedDistanceToCompactZeroSet
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Structure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M.toPrestructure)
    {parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort}
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M.toPrestructure parameter)
    (hcompact : IsCompact predicate.sortZeroSet)
    (hnonempty : predicate.sortZeroSet.Nonempty) :
    StructureDefinablePredicate L Parameters (Context.singleton sort)
      M.toPrestructure parameter where
  toFun := fun tuple ↦ normalizedSetDistance M.toPrestructure sort
    predicate.sortZeroSet (tuple 0)
  exists_formula_uniformly_close := by
    intro ε hε
    have hquarter : 0 < ε / 4 := by positivity
    obtain ⟨δ, hδ, hforces⟩ :=
      predicate.exists_smallValue_forces_close_to_compactZeroSet
        hsaturated hcompact hnonempty hquarter
    let pairDistance : StructureDefinablePredicate L Parameters
        (Context.cons sort (Context.singleton sort)) M.toPrestructure parameter :=
      .ofFormula (ParameterizedFormula.twoPointDistance
        (Parameters := Parameters))
    let zeroValue := predicate.reindexVariables
      (Context.Renaming.singletonToHead
        (domain := Context.singleton sort) sort)
    let penalty := StructureDefinablePredicate.applyConnective
      (Connective.clampedAffine 0 (1 / δ))
      (fun _ : Fin 1 ↦ zeroValue)
    let guarded := StructureDefinablePredicate.applyConnective
      Connective.binaryMax ![pairDistance, penalty]
    let localized := guarded.iInf
    obtain ⟨formula, hformula⟩ :=
      localized.exists_formula_uniformly_close hquarter
    refine ⟨formula, fun tuple ↦ ?_⟩
    let target := normalizedSetDistance M.toPrestructure sort
      predicate.sortZeroSet (tuple 0)
    have hlocalized_le : localized tuple ≤ target := by
      obtain ⟨point, hpoint, hnearest⟩ :=
        hcompact.exists_infDist_eq_dist hnonempty (tuple 0)
      change (⨅ value : M.Carrier sort,
        normalizedDistance M.toPrestructure sort value (tuple 0) ⊔
          Set.projIcc 0 1 zero_le_one
            (0 + (1 / δ) *
              (predicate
                (Context.Renaming.pullAssignment
                  (Context.Renaming.singletonToHead
                    (domain := Context.singleton sort) sort)
                  (Fin.cons value tuple)) : ℝ))) ≤ target
      apply iInf_le_of_le point
      rw [Context.Renaming.pullAssignment_singletonToHead]
      simp only [Fin.cons_zero]
      have hzero : predicate
          (M.toPrestructure.singletonAssignment sort point) = trueValue :=
        hpoint
      rw [hzero]
      have hdistance :
          normalizedDistance M.toPrestructure sort point (tuple 0) = target := by
        apply Subtype.ext
        dsimp only [target]
        rw [normalizedSetDistance_coe_of_nonempty M.toPrestructure sort hnonempty]
        simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
        rw [hnearest, dist_comm]
      rw [hdistance]
      simp [Set.projIcc]
    have htarget_le : (target : ℝ) ≤ (localized tuple : ℝ) + ε / 4 := by
      change (target : ℝ) ≤
        (↑(⨅ value : M.Carrier sort,
          normalizedDistance M.toPrestructure sort value (tuple 0) ⊔
            Set.projIcc 0 1 zero_le_one
              (0 + (1 / δ) *
                (predicate
                  (Context.Renaming.pullAssignment
                    (Context.Renaming.singletonToHead
                      (domain := Context.singleton sort) sort)
                    (Fin.cons value tuple)) : ℝ))) : ℝ) + ε / 4
      rw [Set.Icc.coe_iInf zero_le_one]
      rw [← sub_le_iff_le_add]
      apply le_ciInf
      intro value
      rw [Context.Renaming.pullAssignment_singletonToHead]
      simp only [Fin.cons_zero]
      change (target : ℝ) - ε / 4 ≤
        max (normalizedDistance M.toPrestructure sort value (tuple 0) : ℝ)
          (Set.projIcc 0 1 zero_le_one
            (0 + (1 / δ) *
              (predicate
                (M.toPrestructure.singletonAssignment sort value) : ℝ)) : ℝ)
      by_cases hsmall : (predicate
          (M.toPrestructure.singletonAssignment sort value) : ℝ) < δ
      · have hnear := hforces value hsmall
        have htriangle := normalizedSetDistance_le_add_normalizedDistance
          M.toPrestructure sort hnonempty (tuple 0) value
        have hlower : (target : ℝ) - ε / 4 ≤
            (normalizedDistance M.toPrestructure sort value (tuple 0) : ℝ) := by
          have hsymm :
              (normalizedDistance M.toPrestructure sort value (tuple 0) : ℝ) =
                (normalizedDistance M.toPrestructure sort (tuple 0) value : ℝ) := by
            simp only [normalizedDistance_coe, NNReal.coe_div, nndist_comm]
          rw [hsymm]
          dsimp only [target]
          linarith
        exact hlower.trans (by exact_mod_cast le_max_left _ _)
      · have hfar : δ ≤ (predicate
            (M.toPrestructure.singletonAssignment sort value) : ℝ) :=
          le_of_not_gt hsmall
        have hpenalty : (Set.projIcc 0 1 zero_le_one
            (0 + (1 / δ) *
              (predicate
                (M.toPrestructure.singletonAssignment sort value) : ℝ)) : ℝ) = 1 := by
          change max 0 (min 1 (0 + (1 / δ) *
            (predicate
              (M.toPrestructure.singletonAssignment sort value) : ℝ))) = 1
          have hone : 1 ≤ 0 + (1 / δ) *
              (predicate
                (M.toPrestructure.singletonAssignment sort value) : ℝ) := by
            simp only [zero_add]
            calc
              1 = (1 / δ) * δ := by field_simp
              _ ≤ (1 / δ) *
                  (predicate
                    (M.toPrestructure.singletonAssignment sort value) : ℝ) :=
                mul_le_mul_of_nonneg_left hfar (by positivity)
          rw [min_eq_left hone, max_eq_right zero_le_one]
        rw [hpenalty, max_eq_right
          (normalizedDistance M.toPrestructure sort value (tuple 0)).property.2]
        exact (sub_le_self (target : ℝ) hquarter.le).trans target.property.2
    have hlocalized : dist (localized tuple) target ≤ ε / 4 := by
      change |(localized tuple : ℝ) - (target : ℝ)| ≤ ε / 4
      rw [abs_sub_le_iff]
      constructor
      · apply sub_le_iff_le_add.mpr
        exact (show (localized tuple : ℝ) ≤ (target : ℝ) by
          exact_mod_cast hlocalized_le) |>.trans <| by linarith
      · exact sub_le_iff_le_add.mpr (by simpa [add_comm] using htarget_le)
    calc
      dist (formula.value M.toPrestructure parameter tuple) target ≤
          dist (formula.value M.toPrestructure parameter tuple)
            (localized tuple) + dist (localized tuple) target :=
        dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := by
        exact add_lt_add_of_lt_of_le (hformula tuple) hlocalized
      _ < ε := by linarith

@[simp]
theorem StructureDefinablePredicate.normalizedDistanceToCompactZeroSet_apply
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {M : Structure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M.toPrestructure)
    {parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort}
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.singleton sort) M.toPrestructure parameter)
    (hcompact : IsCompact predicate.sortZeroSet)
    (hnonempty : predicate.sortZeroSet.Nonempty)
    (tuple : M.toPrestructure.Assignment (Context.singleton sort)) :
    predicate.normalizedDistanceToCompactZeroSet hsaturated hcompact hnonempty tuple =
      normalizedSetDistance M.toPrestructure sort predicate.sortZeroSet (tuple 0) :=
  rfl

/-- A nonempty compact zero set of one predicate is a definable set. -/
theorem StructureDefinablePredicate.sortZeroSet_isDefinableSetOver
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M.toPrestructure)
    {A : ∀ parameterSort, Set (M.Carrier parameterSort)}
    {sort : L.SortType}
    (predicate : StructureDefinablePredicate L (fun parameterSort ↦
      A parameterSort) (Context.singleton sort) M.toPrestructure
        (fun _ name ↦ name.1))
    (hcompact : IsCompact predicate.sortZeroSet)
    (hnonempty : predicate.sortZeroSet.Nonempty) :
    IsDefinableSetOver M A predicate.sortZeroSet := by
  exact ⟨predicate.normalizedDistanceToCompactZeroSet
    hsaturated hcompact hnonempty, rfl⟩

/-- The empty set is definable over every parameter family. -/
theorem isDefinableSetOver_empty
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ parameterSort, Set (M.Carrier parameterSort))
    (sort : L.SortType) :
    IsDefinableSetOver M A (∅ : Set (M.Carrier sort)) := by
  refine ⟨StructureDefinablePredicate.ofFormula
    (ParameterizedFormula.constant
      (Parameters := fun parameterSort ↦ A parameterSort)
      (domain := Context.singleton sort) falseValue), ?_⟩
  funext tuple
  change falseValue = normalizedSetDistance M.toPrestructure sort ∅ (tuple 0)
  rw [normalizedSetDistance_empty]

/-- BBHU Proposition 10.6: in an `aleph_1`-saturated structure, every
compact one-variable zero set is a definable set. -/
theorem IsZeroSetOver.isDefinableSetOver_of_isCompact
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M.toPrestructure)
    {A : ∀ parameterSort, Set (M.Carrier parameterSort)}
    {sort : L.SortType} {set : Set (M.Carrier sort)}
    (hzero : IsZeroSetOver M.toPrestructure A (Context.singleton sort)
      {tuple | tuple 0 ∈ set})
    (hcompact : IsCompact set) :
    IsDefinableSetOver M A set := by
  by_cases hnonempty : set.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hnonempty]
    exact isDefinableSetOver_empty M A sort
  obtain ⟨predicate, hpredicate⟩ := hzero
  have hset : predicate.sortZeroSet = set := by
    ext value
    have hmembership := Set.ext_iff.mp hpredicate
      (M.toPrestructure.singletonAssignment sort value)
    simpa only [StructureDefinablePredicate.sortZeroSet, Set.mem_setOf_eq,
      Prestructure.singletonAssignment_zero] using hmembership.symm
  rw [← hset] at hcompact hnonempty ⊢
  exact predicate.sortZeroSet_isDefinableSetOver
    hsaturated hcompact hnonempty

end

end ContinuousLogic
