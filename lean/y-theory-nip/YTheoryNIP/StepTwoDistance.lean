import YTheoryNIP.StepOne

/-! Recovery of the intrinsic seminorm from the source model's signed pairs. -/

namespace YTheoryNIP.StepTwo

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula Filter
open NormFormula NormFormula.HalfGraph
open scoped NNReal RealInnerProductSpace

noncomputable section

/-- Squared distance to a nonempty, sign-symmetric family of unit vectors. -/
theorem infDist_signed_units_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Nonempty ι] (v : ι → H) (hu : ∀ i, ‖v i‖ = 1)
    (hn : ∀ i, ∃ j, v j = -v i) (x : H) :
    Metric.infDist x (Set.range v) ^ 2 =
      ‖x‖ ^ 2 + 1 - 2 * (⨆ i, |⟪x, v i⟫|) := by
  let d := Metric.infDist x (Set.range v)
  let s := ⨆ i, |⟪x, v i⟫|
  have hd : 0 ≤ d := Metric.infDist_nonneg
  have hb : BddAbove (Set.range fun i => |⟪x, v i⟫|) := by
    refine ⟨‖x‖, Set.forall_mem_range.mpr fun i => ?_⟩
    simpa [hu i] using abs_real_inner_le_norm x (v i)
  have hpoint (i : ι) : d ^ 2 ≤ ‖x‖ ^ 2 + 1 - 2 * ⟪x, v i⟫ := by
    have h := Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self (f := v) i)
    rw [dist_eq_norm] at h
    have hs := (sq_le_sq₀ hd (norm_nonneg _)).mpr h
    rw [norm_sub_sq_real, hu i] at hs
    linarith
  change d ^ 2 = ‖x‖ ^ 2 + 1 - 2 * s
  apply le_antisymm
  · have hs : s ≤ (‖x‖ ^ 2 + 1 - d ^ 2) / 2 := by
      apply ciSup_le
      intro i
      obtain ⟨j, hj⟩ := hn i
      have h₁ := hpoint i
      have h₂ := hpoint j
      rw [hj, inner_neg_right] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · by_contra! h
    have hp : 0 ≤ ‖x‖ ^ 2 + 1 - 2 * s := (sq_nonneg d).trans h.le
    have hle : Real.sqrt (‖x‖ ^ 2 + 1 - 2 * s) ≤ d := by
      apply (Metric.le_infDist (Set.range_nonempty v)).mpr
      rintro _ ⟨i, rfl⟩
      rw [dist_eq_norm, ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
        Real.sq_sqrt hp, norm_sub_sq_real, hu i]
      linarith [(le_abs_self (⟪x, v i⟫)).trans (le_ciSup hb i)]
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hd).mpr hle
    rw [Real.sq_sqrt hp] at hsq
    exact h.not_ge hsq

section Source

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  (hM : Theory.Models theoryY (banachModel M))

abbrev H := HilbertCarrier M hM

/-- A genuine intrinsic source edge, viewed in the recovered Hilbert space. -/
def edgeVector (e : Edge (StepOne.sourceModel hM)) : H hM :=
  ⟨(e.val : RationalNormBall M 2).val⟩

theorem edgeVector_norm (e : Edge (StepOne.sourceModel hM)) : ‖edgeVector hM e‖ = 1 := by
  change recover .hilbert (e.val : RationalNormBall M 2).val = 1
  rw [recover_eq_ball .hilbert hM (by norm_num : (0 : ℚ≥0) < 2) e.val]
  exact unit_of_edge_zero _ hM e.val e.property

theorem edgeVector_neg (e : Edge (StepOne.sourceModel hM)) :
    edgeVector hM (negEdge _ e) = -edgeVector hM e := rfl

def innerSup (x : H hM) : ℝ := ⨆ e, |⟪x, edgeVector hM e⟫|

/-- Lemma 3.2 in the recovered Hilbert space, on its original Banach ball. -/
theorem source_infDist_edges (x : RationalNormBall M 2) :
    Metric.infDist (⟨x.val⟩ : H hM) (Set.range (edgeVector hM)) =
      edgeValue (banachModel M) x := by
  let P := StepOne.sourceModel hM
  letI : MetricSpace (HilbertBall P.model) := hilbertBallMetric P.model hM
  let g (y : HilbertBall P.model) : H hM := ⟨(y : RationalNormBall M 2).val⟩
  have hg : Isometry g := Isometry.of_dist_eq fun y z => by
    change dist (g y) (g z) = hDist (banachModel M) y z
    rw [dist_eq_norm, hDist_recovered hM]
  have he : g '' {z : HilbertBall P.model | edgeValue P.pre z = 0} =
      Set.range (edgeVector hM) := by
    ext y
    exact ⟨fun ⟨z, hz, he⟩ => ⟨⟨z, hz⟩, he⟩, fun ⟨e, he⟩ => ⟨e.val, e.property, he⟩⟩
  rw [← he]
  exact (Metric.infDist_image (x := x) (t := {z : HilbertBall P.model | edgeValue P.pre z = 0}) hg).trans (edge_infDist_of_models P.model hM P.complete x)

set_option maxHeartbeats 500000 in
/-- The signed inner-product formula on the original second ball. -/
theorem recover_q_eq_innerSup_ball (x : RationalNormBall M 2) :
    recover .seminorm x.val = Real.sqrt 2 * innerSup hM ⟨x.val⟩ := by
  have hs := infDist_signed_units_sq (edgeVector hM) (edgeVector_norm hM)
    (fun e => ⟨negEdge _ e, edgeVector_neg hM e⟩) (⟨x.val⟩ : H hM)
  change Metric.infDist (⟨x.val⟩ : H hM) (Set.range (edgeVector hM)) ^ 2 =
    recover .hilbert x.val ^ 2 + 1 - 2 * innerSup hM ⟨x.val⟩ at hs
  rw [source_infDist_edges hM, edgeValue, Real.sq_sqrt (le_max_left _ _)] at hs
  have hR : (0 : ℚ≥0) < 2 := by norm_num
  have hv : recover .hilbert x.val = hilbertNormValue (banachModel M) 2 x :=
    recover_eq_ball .hilbert hM hR x
  have hh : recover .hilbert x.val ^ 2 = hilbertSquareValue (banachModel M) 2 x := by
    rw [hv]
    exact Real.sq_sqrt (hilbertSquareValue_nonneg (banachModel M) 2 hR x)
  have hq : recover .seminorm x.val = qValue (banachModel M) 2 x :=
    recover_eq_ball .seminorm hM hR x
  have hqbound := (recover_comparisons hM x.val).2.2
  have hroot : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hr := mul_le_mul_of_nonneg_left hqbound (Real.sqrt_nonneg 2)
  rw [← mul_assoc, hroot] at hr
  rw [← hh, ← hq, max_eq_right (by nlinarith [sq_nonneg (recover .hilbert x.val - 1)])] at hs
  have he : Real.sqrt 2 * recover .seminorm x.val = 2 * innerSup hM ⟨x.val⟩ := by linarith
  apply mul_left_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
  rw [he, ← mul_assoc, hroot]

/-- The signed inner-product formula on every source vector, by homogeneity. -/
theorem recover_q_eq_innerSup (x : M) :
    recover .seminorm x = Real.sqrt 2 * innerSup hM ⟨x⟩ := by
  let t := 1 / (‖x‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : ‖t • x‖ ≤ (2 : ℚ≥0) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change t * ‖x‖ ≤ 2
    dsimp [t]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [norm_nonneg x]
  have h := recover_q_eq_innerSup_ball hM ⟨t • x, hb⟩
  have hscale : innerSup hM (t • (⟨x⟩ : H hM)) = t * innerSup hM ⟨x⟩ := by
    unfold innerSup
    simp_rw [real_inner_smul_left, abs_mul, abs_of_pos ht]
    have hB : BddAbove (Set.range fun e => |⟪(⟨x⟩ : H hM), edgeVector hM e⟫|) := by
      refine ⟨‖(⟨x⟩ : H hM)‖, Set.forall_mem_range.mpr fun e => ?_⟩
      simpa [edgeVector_norm] using abs_real_inner_le_norm (⟨x⟩ : H hM) (edgeVector hM e)
    exact ((OrderIso.mulLeft₀ t ht).map_ciSup hB).symm
  change recover .seminorm (t • x) =
    Real.sqrt 2 * innerSup hM (t • (⟨x⟩ : H hM)) at h
  rw [recover_smul .seminorm hM, abs_of_pos ht, hscale] at h
  apply mul_left_cancel₀ ht.ne'
  linarith only [h, show Real.sqrt 2 * (t * innerSup hM ⟨x⟩) =
    t * (Real.sqrt 2 * innerSup hM ⟨x⟩) by ring]

end Source
end
end YTheoryNIP.StepTwo
