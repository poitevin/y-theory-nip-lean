import YTheoryNIP.BanachBallPower
import YTheoryNIP.IntrinsicComparison
import YTheoryNIP.RestrictedQuantification
import ContinuousLogic.Los

/-! Rational-ball and analytic ultrapowers on representatives. -/

namespace YTheoryNIP.StepOne

open Filter ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph
open scoped Topology NNReal ENNReal

noncomputable section

variable {Ω : Type*} (U : Ultrafilter Ω)

abbrev BallFamily := BanachBallPower.BallFamily U Y
abbrev ballPower := BanachBallPower.ballPower U Y
abbrev ballClass := BanachBallPower.ballClass U Y
abbrev banachFamily := BanachBallPower.banachFamily U Y

def hilbertFamily (R : ℚ≥0) (x : BallFamily U R) : lp (fun _ : Ω => HilbertSpace) ∞ :=
  boundedFamily (fun w => (x w).val.toHilbert) R
    (fun w => (Y.hilbert_norm_le_norm (x w).val).trans (x w).property)

theorem representative_dist_eq (R : ℚ≥0) (x y : BallFamily U R) :
    dist x y = dist (ofBounded U (banachFamily U R x)) (ofBounded U (banachFamily U R y)) :=
  BanachBallPower.representative_dist_eq U Y R x y

abbrev ballToBanach := BanachBallPower.ballToBanach U Y

theorem ballToBanach_isometry (R : ℚ≥0) : Isometry (ballToBanach U R) :=
  BanachBallPower.ballToBanach_isometry U Y R

@[simp] theorem ballToBanach_ballClass (R : ℚ≥0) (x : BallFamily U R) :
    ballToBanach U R (ballClass U R x) = ofBounded U (banachFamily U R x) :=
  BanachBallPower.ballToBanach_ballClass U Y R x

private theorem hilbertRepresentative_lipschitz (R : ℚ≥0) :
    LipschitzWith 1 (fun x : BallFamily U R => ofBounded U (hilbertFamily U R x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, representative_dist_eq U R, dist_eq_norm, dist_eq_norm,
    ← ofBounded_sub, ← ofBounded_sub]
  apply le_of_tendsto_of_tendsto (tendsto_norm_ofBounded U _) (tendsto_norm_ofBounded U _)
  exact .of_forall fun w => by
    change ‖(x w).val.toHilbert - (y w).val.toHilbert‖ ≤ ‖(x w).val - (y w).val‖
    exact Y.hilbert_norm_le_norm ((x w).val - (y w).val)

/-- The Hilbert realization of a logical rational-ball sort. -/
def ballToHilbert (R : ℚ≥0) : (ballPower U).Carrier R → BanachUltrapower U HilbertSpace :=
  BanachBallPower.extendBall U Y R (fun x => ofBounded U (hilbertFamily U R x))

theorem ballToHilbert_continuous (R : ℚ≥0) : Continuous (ballToHilbert U R) :=
  (UniformSpace.Completion.uniformContinuous_extension).continuous

@[simp] theorem ballToHilbert_ballClass (R : ℚ≥0) (x : BallFamily U R) :
    ballToHilbert U R (ballClass U R x) = ofBounded U (hilbertFamily U R x) :=
  BanachBallPower.extendBall_apply U Y R (hilbertRepresentative_lipschitz U R).uniformContinuous x

theorem ballToHilbert_injective (R : ℚ≥0) : Function.Injective (ballToHilbert U R) := by
  have hd (xy : (ballPower U).Carrier R × (ballPower U).Carrier R) :
      dist xy.1 xy.2 ≤ Real.sqrt 3 * dist (ballToHilbert U R xy.1) (ballToHilbert U R xy.2) := by
    let g := ballClass U R
    have hg : DenseRange g :=
      (ReducedProduct.rawPrestructure U (fun _ => concreteY)).denseRange_toCompletedCarrier R
    apply isClosed_property (hg.prodMap hg)
      (isClosed_le (continuous_fst.dist continuous_snd)
        (continuous_const.mul (((ballToHilbert_continuous U R).comp continuous_fst).dist
          ((ballToHilbert_continuous U R).comp continuous_snd)))) ?_ xy
    rintro ⟨a,b⟩
    change dist (ballClass U R a) (ballClass U R b) ≤
      Real.sqrt 3 * dist (ballToHilbert U R (ballClass U R a)) (ballToHilbert U R (ballClass U R b))
    rw [(show Isometry g from
      (ReducedProduct.rawPrestructure U (fun _ => concreteY)).toCompletedCarrier_isometry R).dist_eq,
      representative_dist_eq U R, ballToHilbert_ballClass, ballToHilbert_ballClass,
      dist_eq_norm, dist_eq_norm, ← ofBounded_sub, ← ofBounded_sub]
    apply le_of_tendsto_of_tendsto (tendsto_norm_ofBounded U _)
      ((tendsto_norm_ofBounded U _).const_mul (Real.sqrt 3))
    exact .of_forall fun w => by
      change ‖(a w).val - (b w).val‖ ≤
        Real.sqrt 3 * ‖(a w).val.toHilbert - (b w).val.toHilbert‖
      exact Y.norm_le_sqrtThree_mul_hilbert_norm ((a w).val - (b w).val)
  intro x y h
  have hxy := hd (x,y)
  change dist x y ≤ Real.sqrt 3 * dist (ballToHilbert U R x) (ballToHilbert U R y) at hxy
  rw [h, dist_self, mul_zero] at hxy
  apply (ballPower U).eq_of_nndist_eq_zero
  rw [← NNReal.coe_eq_zero, coe_nndist]
  exact le_antisymm hxy dist_nonneg

theorem tendsto_ball_formula_assignment {n : ℕ} {Γ : Context language n}
    (φ : Formula language Γ) (a : (i : Fin n) → BallFamily U (Γ i)) :
    Tendsto (fun w => (φ.realize concreteY (fun i => a i w) : ℝ)) U
      (𝓝 (φ.realize (ballPower U).toPrestructure (fun i => ballClass U (Γ i) (a i)) : ℝ)) := by
  have h := ReducedProduct.formula_realize_completed U (fun _ => concreteY) φ a
  change φ.realize _ (fun i => ballClass U (Γ i) (a i)) =
    TruthValue.ultralimit U (fun w => φ.realize concreteY (fun i => a i w)) at h
  rw [h]
  exact continuous_subtype_val.continuousAt.tendsto.comp (Ultralimit.tendsto_along _ _)

theorem tendsto_ball_formula (R : ℚ≥0) (φ : Formula language (fun _ : Fin 1 => R))
    (x : BallFamily U R) :
    Tendsto (fun w => (φ.realize concreteY (fun _ => x w) : ℝ)) U
      (𝓝 (φ.realize (ballPower U).toPrestructure (fun _ => ballClass U R x) : ℝ)) :=
  tendsto_ball_formula_assignment U φ (fun _ => x)

theorem tendsto_ball_banach (R : ℚ≥0) (x : BallFamily U R) :
    Tendsto (fun w => ‖(x w).val‖) U
      (𝓝 (banachNormValue (ballPower U).toPrestructure R (ballClass U R x))) := by
  have h := (tendsto_ball_formula U R (banachNormFormula R) x).const_mul (boundary R)
  change Tendsto (fun w => banachNormValue concreteY R (x w)) U _ at h
  simpa only [banachNormValue_Y] using h

theorem tendsto_ball_hilbert_sq (R : ℚ≥0) (hR : 0 < R) (x : BallFamily U R) :
    Tendsto (fun w => ‖(x w).val.toHilbert‖ ^ 2) U
      (𝓝 (hilbertSquareValue (ballPower U).toPrestructure R (ballClass U R x))) := by
  have h := (tendsto_ball_formula U R (hilbertSquareFormula R) x).div_const (squareScale R)
  change Tendsto (fun w => hilbertSquareValue concreteY R (x w)) U _ at h
  simpa only [hilbertSquareValue_Y R hR] using h

theorem tendsto_ball_hilbert (R : ℚ≥0) (hR : 0 < R) (x : BallFamily U R) :
    Tendsto (fun w => ‖(x w).val.toHilbert‖) U
      (𝓝 (hilbertNormValue (ballPower U).toPrestructure R (ballClass U R x))) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_ball_hilbert_sq U R hR x)
  change Tendsto (fun w => Real.sqrt (‖(x w).val.toHilbert‖ ^ 2)) U _ at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

theorem tendsto_ball_q (R : ℚ≥0) (hR : 0 < R) (x : BallFamily U R) :
    Tendsto (fun w => qSeminorm (x w).val.toHilbert) U
      (𝓝 (qValue (ballPower U).toPrestructure R (ballClass U R x))) := by
  have hs := ((tendsto_ball_banach U R x).pow 2).sub (tendsto_ball_hilbert_sq U R hR x)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (0 : ℝ))).max hs)
  have he (w : Ω) : Real.sqrt (max 0 (‖(x w).val‖ ^ 2 - ‖(x w).val.toHilbert‖ ^ 2)) =
      qSeminorm (x w).val.toHilbert := by
    rw [← banachNormValue_Y R (x w), ← hilbertSquareValue_Y R hR (x w)]
    exact qValue_Y R hR (x w)
  change Tendsto (fun w => Real.sqrt (max 0 (‖(x w).val‖ ^ 2 - ‖(x w).val.toHilbert‖ ^ 2))) U _ at h
  simpa only [he] using h

theorem ball_hilbert_eq_norm (R : ℚ≥0) (hR : 0 < R) (x : BallFamily U R) :
    hilbertNormValue (ballPower U).toPrestructure R (ballClass U R x) =
      ‖ofBounded U (hilbertFamily U R x)‖ :=
  tendsto_nhds_unique (tendsto_ball_hilbert U R hR x)
    (tendsto_norm_ofBounded U (hilbertFamily U R x))

theorem ball_q_eq_coordinate_sup (R : ℚ≥0) (hR : 0 < R) (x : BallFamily U R) :
    qValue (ballPower U).toPrestructure R (ballClass U R x) =
      ⨆ e : CellGraph.Cell (Index U), |ultraCellCoordinate U (ofBounded U (hilbertFamily U R x)) e| :=
  (tendsto_nhds_unique (tendsto_ball_q U R hR x)
    (tendsto_ultraQRep U (hilbertFamily U R x))).trans
    (ultraQRep_eq_coordinate_sup U (hilbertFamily U R x))

end
end YTheoryNIP.StepOne
