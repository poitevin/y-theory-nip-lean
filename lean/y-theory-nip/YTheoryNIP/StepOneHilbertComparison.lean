import YTheoryNIP.StepOneBanachComparison
import YTheoryNIP.StepOneIntrinsicPower
import Mathlib.Analysis.Normed.Operator.Extend

/-! The recovered Hilbert geometry on the analytic Banach ultrapower. -/

namespace YTheoryNIP.StepOne

open Filter ContinuousLogic ContinuousLogic.Examples IntrinsicFormula CellGraph
open NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph
open scoped Topology NNReal ENNReal

noncomputable section

variable {Ω : Type*} (U : Ultrafilter Ω)

private def toHilbertFamily (x : lp (fun _ : Ω => Y) ∞) : lp (fun _ : Ω => HilbertSpace) ∞ :=
  boundedFamily (fun w => (x w).toHilbert) ‖x‖ (fun w =>
    (Y.hilbert_norm_le_norm (x w)).trans (lp.norm_apply_le_norm (by simp) x w))

private def hilbertOnSequences : UltraSequence U Y →L[ℝ] BanachUltrapower U HilbertSpace :=
  (show UltraSequence U Y →ₗ[ℝ] BanachUltrapower U HilbertSpace from
    { toFun := fun x => ofBounded U (toHilbertFamily x.bounded)
      map_add' := by
        intro x y
        rw [← ofBounded_add]
        exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
      map_smul' := by
        intro r x
        rw [← ofBounded_smul]
        exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl) }).mkContinuous 1 (by
    intro x
    rw [one_mul]
    exact le_of_tendsto_of_tendsto (tendsto_norm_ofBounded U (toHilbertFamily x.bounded))
      (UltraSequence.tendsto_norm U x) (.of_forall fun w => Y.hilbert_norm_le_norm (x.bounded w)))

/-- The concrete renorming map extended to the analytic ultrapowers. -/
def ultraToHilbert : BanachUltrapower U Y →L[ℝ] BanachUltrapower U HilbertSpace :=
  (hilbertOnSequences U).extend UniformSpace.Completion.toComplL

@[simp] theorem ultraToHilbert_ofBounded (x : lp (fun _ : Ω => Y) ∞) :
    ultraToHilbert U (ofBounded U x) = ofBounded U (toHilbertFamily x) :=
  (hilbertOnSequences U).extend_eq UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) ⟨x⟩

theorem norm_ultraToHilbert_comparisons (x : BanachUltrapower U Y) :
    ‖ultraToHilbert U x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt 3 * ‖ultraToHilbert U x‖ := by
  refine UniformSpace.Completion.induction_on
    (p := fun y : BanachUltrapower U Y => ‖ultraToHilbert U y‖ ≤ ‖y‖ ∧
      ‖y‖ ≤ Real.sqrt 3 * ‖ultraToHilbert U y‖) x
    ((isClosed_le ((ultraToHilbert U).continuous.norm) continuous_norm).inter
      (isClosed_le continuous_norm (continuous_const.mul ((ultraToHilbert U).continuous.norm)))) ?_
  intro a
  change ‖ultraToHilbert U (ofBounded U a.bounded)‖ ≤ ‖ofBounded U a.bounded‖ ∧
    ‖ofBounded U a.bounded‖ ≤ Real.sqrt 3 * ‖ultraToHilbert U (ofBounded U a.bounded)‖
  rw [ultraToHilbert_ofBounded]
  constructor
  · exact le_of_tendsto_of_tendsto (tendsto_norm_ofBounded U _)
      (tendsto_norm_ofBounded U _) (.of_forall fun w => Y.hilbert_norm_le_norm (a.bounded w))
  · exact le_of_tendsto_of_tendsto (tendsto_norm_ofBounded U _)
      ((tendsto_norm_ofBounded U _).const_mul (Real.sqrt 3))
      (.of_forall fun w => Y.norm_le_sqrtThree_mul_hilbert_norm (a.bounded w))

/-- The Hilbert realization has the same vectors as the Banach ultrapower,
with the two equivalent norms compared above. -/
theorem ultraToHilbert_bijective : Function.Bijective (ultraToHilbert U) := by
  have han : AntilipschitzWith ⟨Real.sqrt 3, Real.sqrt_nonneg _⟩ (ultraToHilbert U) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (norm_ultraToHilbert_comparisons U (x - y)).2
  refine ⟨han.injective, fun x => ?_⟩
  have hc := han.isClosed_range (ultraToHilbert U).uniformContinuous
  change x ∈ Set.range (ultraToHilbert U)
  refine UniformSpace.Completion.induction_on
    (p := fun x => x ∈ Set.range (ultraToHilbert U)) x hc ?_
  intro a
  let x := a.bounded
  let b := boundedFamily (fun w => (⟨x w⟩ : Y)) (Real.sqrt 3 * ‖x‖)
    (fun w => (Y.norm_le_sqrtThree_mul_hilbert_norm ⟨x w⟩).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x w) (Real.sqrt_nonneg _)))
  refine ⟨ofBounded U b, ?_⟩
  rw [ultraToHilbert_ofBounded]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

theorem ballToHilbert_eq (R : ℚ≥0) (x : (ballPower U).Carrier R) :
    ballToHilbert U R x = ultraToHilbert U (ballToBanach U R x) := by
  apply isClosed_property
    ((ReducedProduct.rawPrestructure U (fun _ => concreteY)).denseRange_toCompletedCarrier R)
    (isClosed_eq (ballToHilbert_continuous U R)
      ((ultraToHilbert U).continuous.comp (ballToBanach_isometry U R).continuous)) ?_ x
  intro a
  change ballToHilbert U R (ballClass U R a) =
    ultraToHilbert U (ballToBanach U R (ballClass U R a))
  rw [ballToHilbert_ballClass, ballToBanach_ballClass, ultraToHilbert_ofBounded]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

private theorem continuous_ballFormula (R : ℚ≥0) (φ : Formula language (fun _ : Fin 1 => R)) :
    Continuous (fun x : (ballPower U).Carrier R =>
      (φ.realize (ballPower U).toPrestructure (fun _ => x) : ℝ)) :=
  continuous_subtype_val.comp ((φ.realize_uniformContinuous _).continuous.comp
    (continuous_pi fun _ => continuous_id))

theorem ball_h_eq (R : ℚ≥0) (hR : 0 < R) (x : (ballPower U).Carrier R) :
    hilbertNormValue (ballPower U).toPrestructure R x = ‖ballToHilbert U R x‖ := by
  have hc : Continuous (hilbertNormValue (ballPower U).toPrestructure R) :=
    Real.continuous_sqrt.comp ((continuous_ballFormula U R (hilbertSquareFormula R)).div_const _)
  apply isClosed_property
    ((ReducedProduct.rawPrestructure U (fun _ => concreteY)).denseRange_toCompletedCarrier R)
    (isClosed_eq hc (ballToHilbert_continuous U R).norm) ?_ x
  intro a
  change hilbertNormValue (ballPower U).toPrestructure R (ballClass U R a) =
    ‖ballToHilbert U R (ballClass U R a)‖
  rw [ballToHilbert_ballClass]
  exact ball_hilbert_eq_norm U R hR a

theorem ball_q_eq (R : ℚ≥0) (hR : 0 < R) (x : (ballPower U).Carrier R) :
    qValue (ballPower U).toPrestructure R x =
      ⨆ e : Cell (Index U), |ultraCellCoordinate U (ballToHilbert U R x) e| := by
  have hc : Continuous (qValue (ballPower U).toPrestructure R) := by
    unfold qValue banachNormValue hilbertSquareValue
    exact Real.continuous_sqrt.comp (continuous_const.max
      (((continuous_const.mul (continuous_ballFormula U R (banachNormFormula R))).pow 2).sub
        ((continuous_ballFormula U R (hilbertSquareFormula R)).div_const _)))
  let F (x : (ballPower U).Carrier R) :=
    ‖ballToHilbert U R x‖ ^ 2 + 1 - Metric.infDist (ballToHilbert U R x) (ultraEdges U) ^ 2
  have hF : Continuous F :=
    (((ballToHilbert_continuous U R).norm.pow 2).add continuous_const).sub
      (((Metric.lipschitz_infDist_pt (ultraEdges U)).continuous.comp
        (ballToHilbert_continuous U R)).pow 2)
  have hx : Real.sqrt 2 * qValue (ballPower U).toPrestructure R x = F x := by
    apply isClosed_property
      ((ReducedProduct.rawPrestructure U (fun _ => concreteY)).denseRange_toCompletedCarrier R)
      (isClosed_eq (continuous_const.mul hc) hF) ?_ x
    intro a
    change Real.sqrt 2 * qValue (ballPower U).toPrestructure R (ballClass U R a) =
      ‖ballToHilbert U R (ballClass U R a)‖ ^ 2 + 1 -
      Metric.infDist (ballToHilbert U R (ballClass U R a)) (ultraEdges U) ^ 2
    rw [ballToHilbert_ballClass, infDist_ultraEdges_sq, ball_q_eq_coordinate_sup U R hR a]
    ring
  dsimp [F] at hx
  rw [infDist_ultraEdges_sq] at hx
  apply mul_left_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
  linarith

/-- The intrinsic Hilbert norm and seminorm restrict along any elementary
embedding, in the prescribed rational sort. -/
theorem quantities_along_elementary {A B : Prestructure language}
    (f : ContinuousLogic.ElementaryEmbedding A B) (R : ℚ≥0) (x : A.Carrier R) :
    hilbertNormValue B R (f R x) = hilbertNormValue A R x ∧
    qValue B R (f R x) = qValue A R x := by
  have hh := f.map_formula (hilbertSquareFormula R) (fun _ => x)
  have hb := f.map_formula (banachNormFormula R) (fun _ => x)
  change (hilbertSquareFormula R).realize A (fun _ => x) =
    (hilbertSquareFormula R).realize B (fun _ => f R x) at hh
  change (banachNormFormula R).realize A (fun _ => x) =
    (banachNormFormula R).realize B (fun _ => f R x) at hb
  exact ⟨by simp only [hilbertNormValue, hilbertSquareValue, ← hh],
    by simp only [qValue, banachNormValue, hilbertSquareValue, ← hh, ← hb]⟩

theorem analytic_h_q (R : ℚ≥0) (hR : 0 < R) (x : (analyticPowerPre U).Carrier R) :
    hilbertNormValue (analyticPowerPre U) R x = ‖ultraToHilbert U x.val‖ ∧
    qValue (analyticPowerPre U) R x =
      ⨆ e : Cell (Index U), |ultraCellCoordinate U (ultraToHilbert U x.val) e| := by
  let F := ballPowerIso U
  let y := F.symm R x
  have hy : F R y = x := (F.toEquiv R).apply_symm_apply x
  have h := quantities_along_elementary (ContinuousLogic.ElementaryEmbedding.ofIsomorphism F) R y
  change hilbertNormValue (analyticPowerPre U) R (F R y) = _ ∧
    qValue (analyticPowerPre U) R (F R y) = _ at h
  rw [hy] at h
  have hval : ballToBanach U R y = x.val := congrArg Subtype.val hy
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · rw [ball_h_eq U R hR, ballToHilbert_eq, hval]
  · rw [ball_q_eq U R hR, ballToHilbert_eq, hval]

/-- On a bounded representative family in a positive ball, the intrinsic
values in the analytic ultrapower are the two corresponding ultralimits. -/
theorem tendsto_analytic_h_q (R : ℚ≥0) (hR : 0 < R) (x : BallFamily U R) :
    let a := ballPowerIso U R (ballClass U R x)
    Tendsto (fun w => ‖(x w).val.toHilbert‖) U
        (𝓝 (hilbertNormValue (analyticPowerPre U) R a)) ∧
      Tendsto (fun w => qSeminorm (x w).val.toHilbert) U
        (𝓝 (qValue (analyticPowerPre U) R a)) := by
  have h := quantities_along_elementary
    (ContinuousLogic.ElementaryEmbedding.ofIsomorphism (ballPowerIso U)) R (ballClass U R x)
  exact ⟨h.1.symm ▸ tendsto_ball_hilbert U R hR x, h.2.symm ▸ tendsto_ball_q U R hR x⟩


/-- Equation (13) on the actual second ball of the analytic Banach ultrapower. -/
theorem analytic_edgeValue_eq_infDist (x : (analyticPowerPre U).Carrier (2 : ℚ≥0)) :
    edgeValue (analyticPowerPre U) x =
      Metric.infDist (ultraToHilbert U x.val) (ultraEdges U) := by
  have hx := analytic_h_q U 2 (by norm_num) x
  have hsq : hilbertNormValue (analyticPowerPre U) 2 x ^ 2 =
      hilbertSquareValue (analyticPowerPre U) 2 x :=
    Real.sq_sqrt (hilbertSquareValue_nonneg _ 2 (by norm_num) _)
  rw [edgeValue, ← hsq, hx.1, hx.2, ← infDist_ultraEdges_sq U, max_eq_right (sq_nonneg _),
    Real.sqrt_sq Metric.infDist_nonneg]

/-- The actual analytic second-ball zero set has exactly the signed coordinate pairs
as its Hilbert image. -/
theorem analytic_intrinsic_edge_image :
    (fun x : (analyticPowerPre U).Carrier (2 : ℚ≥0) => ultraToHilbert U x.val) ''
      {x | edgeValue (analyticPowerPre U) x = 0} = ultraEdges U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_setOf_eq, analytic_edgeValue_eq_infDist] at hx
    exact ((ultraEdges_closed U).mem_iff_infDist_zero (ultraEdges_nonempty U)).mpr hx
  · intro hy
    obtain ⟨x, hx, he⟩ := (show y ∈ ballToHilbert U 2 ''
      {x | edgeValue (ballPower U).toPrestructure x = 0} by
        rw [image_intrinsic_edges]
        exact hy)
    let a := ballPowerIso U (2 : ℚ≥0) x
    have ha : ultraToHilbert U a.val = y := (ballToHilbert_eq U 2 x).symm.trans he
    refine ⟨a, ?_, ha⟩
    rw [Set.mem_setOf_eq, analytic_edgeValue_eq_infDist, ha]
    exact ((ultraEdges_closed U).mem_iff_infDist_zero (ultraEdges_nonempty U)).mp hy


end
end YTheoryNIP.StepOne
