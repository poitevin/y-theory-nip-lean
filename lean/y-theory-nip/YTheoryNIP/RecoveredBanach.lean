import YTheoryNIP.IntrinsicNormLaws
import YTheoryNIP.IntrinsicMetric
import Mathlib.Analysis.InnerProductSpace.OfNorm

/-! Recovering the Hilbert norm and seminorm on the entire Banach carrier. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev banachModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (standardRationalBanachBallStructure (E := E)).toPrestructure

omit [NormedSpace ℝ E] in
theorem existsBall (x : E) : ∃ R : ℚ≥0, 0 < R ∧ ‖x‖ ≤ (R : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine ⟨(n : ℚ≥0) + 1, by positivity, ?_⟩
  push_cast
  linarith

/-- Decode the bounded-sort predicate on any positive rational ball containing
the given vector. The choice of radius is immaterial in models of the theory. -/
def recover (k : Quantity) (x : E) : ℝ :=
  k.value (banachModel E) (Classical.choose (existsBall x))
    ⟨x, (Classical.choose_spec (existsBall x)).2⟩

private theorem quantity_coherence (k : Quantity)
    (hE : Theory.Models theoryY (banachModel E)) {R S : ℚ≥0}
    (hR : 0 < R) (h : R ≤ S) (x : RationalNormBall E R) :
    k.value (banachModel E) R x =
      k.value (banachModel E) S (rationalBallInclusion h x) := by
  have he := hilbertSquareValue_inclusion (banachModel E) hE hR h x
  change hilbertSquareValue (banachModel E) R x =
    hilbertSquareValue (banachModel E) S (rationalBallInclusion h x) at he
  cases k
  · unfold Quantity.value hilbertNormValue
    rw [he]
  · unfold Quantity.value qValue
    rw [he]
    have hN (r : ℚ≥0) (y : RationalNormBall E r) :
        banachNormValue (banachModel E) r y = ‖y.val‖ := by
      rw [banachNormValue, eval_banachNormFormula, mul_div_cancel₀ _ (boundary_pos r).ne']
    rw [hN, hN]
    rfl

/-- The global quantity agrees with its parameter-free predicate on every
positive rational ball containing the vector. -/
theorem recover_eq_ball (k : Quantity) (hE : Theory.Models theoryY (banachModel E))
    {R : ℚ≥0} (hR : 0 < R) (x : RationalNormBall E R) :
    recover k x.val = k.value (banachModel E) R x := by
  unfold recover
  let S := Classical.choose (existsBall x.val)
  let y : RationalNormBall E S := ⟨x.val, (Classical.choose_spec (existsBall x.val)).2⟩
  have hS : 0 < S := (Classical.choose_spec (existsBall x.val)).1
  change k.value (banachModel E) S y = _
  have h₁ := quantity_coherence k hE hS (le_max_left S R) y
  have h₂ := quantity_coherence k hE hR (le_max_right S R) x
  exact h₁.trans h₂.symm

theorem recover_nonneg (k : Quantity) (x : E) : 0 ≤ recover k x := by
  cases k <;> exact Real.sqrt_nonneg _

private theorem BanachValue (R : ℚ≥0) (x : RationalNormBall E R) :
    banachNormValue (banachModel E) R x = ‖x.val‖ := by
  rw [banachNormValue, eval_banachNormFormula, mul_div_cancel₀ _ (boundary_pos R).ne']

theorem recover_comparisons (hE : Theory.Models theoryY (banachModel E)) (x : E) :
    recover .hilbert x ≤ ‖x‖ ∧
      ‖x‖ ≤ Real.sqrt 3 * recover .hilbert x ∧
      recover .seminorm x ≤ Real.sqrt 2 * recover .hilbert x := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  let y : RationalNormBall E R := ⟨x, hx⟩
  have h := norm_comparisons_of_models (banachModel E) hE R hR y
  rw [BanachValue] at h
  change (_ ∧ Quantity.value .hilbert (banachModel E) R y ≤ ‖x‖) ∧
    (‖x‖ ≤ Real.sqrt 3 * Quantity.value .hilbert (banachModel E) R y ∧
      Quantity.value .seminorm (banachModel E) R y ≤ Real.sqrt 2 * Quantity.value .hilbert (banachModel E) R y) at h
  rw [← recover_eq_ball .hilbert hE hR y, ← recover_eq_ball .seminorm hE hR y] at h
  exact ⟨h.1.2, h.2⟩

theorem recover_decomposition (hE : Theory.Models theoryY (banachModel E)) (x : E) :
    ‖x‖ ^ 2 = recover .hilbert x ^ 2 + recover .seminorm x ^ 2 := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  let y : RationalNormBall E R := ⟨x, hx⟩
  have h := norm_square_decomposition_of_models (banachModel E) hE R hR y
  rw [BanachValue] at h
  change ‖x‖ ^ 2 = Quantity.value .hilbert (banachModel E) R y ^ 2 + Quantity.value .seminorm (banachModel E) R y ^ 2 at h
  rwa [← recover_eq_ball .hilbert hE hR y, ← recover_eq_ball .seminorm hE hR y] at h

theorem recover_le_norm (k : Quantity) (hE : Theory.Models theoryY (banachModel E)) (x : E) :
    recover k x ≤ ‖x‖ := by
  cases k
  · exact (recover_comparisons hE x).1
  · exact (sq_le_sq₀ (recover_nonneg _ _) (norm_nonneg x)).mp (by
      linarith [recover_decomposition hE x, sq_nonneg (recover .hilbert x)])

theorem recover_zero (k : Quantity) (hE : Theory.Models theoryY (banachModel E)) :
    recover k (0 : E) = 0 := by
  apply le_antisymm _ (recover_nonneg _ _)
  simpa using recover_le_norm k hE (0 : E)

theorem recover_triangle (k : Quantity) (hE : Theory.Models theoryY (banachModel E))
    (x y : E) : recover k (x + y) ≤ recover k x + recover k y := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  obtain ⟨S, hS, hy⟩ := existsBall y
  let a : (banachModel E).Assignment (pairContext R S) :=
    Fin.cons (⟨x, hx⟩ : RationalNormBall E R) (fun _ => ⟨y, hy⟩)
  have h := quantity_triangle k (banachModel E) hE hR hS a
  rw [← recover_eq_ball k hE (add_pos hR hS) ((plusTerm R S).realize (banachModel E) a),
    ← recover_eq_ball k hE hR (a 0), ← recover_eq_ball k hE hS (a 1)] at h
  exact h

theorem recover_rat_smul (k : Quantity) (hE : Theory.Models theoryY (banachModel E))
    (a : ℚ) (x : E) : recover k ((a : ℝ) • x) = |(a : ℝ)| * recover k x := by
  by_cases ha : a = 0
  · simp [ha, recover_zero k hE]
  obtain ⟨R, hR, hx⟩ := existsBall x
  let y : RationalNormBall E R := ⟨x, hx⟩
  have hp : 0 < a.nnabs * R := mul_pos (by
    rw [pos_iff_ne_zero]
    intro hh
    have hq := congrArg (fun r : ℚ≥0 => (r : ℚ)) hh
    exact ha (abs_eq_zero.mp hq)) hR
  have h := quantity_rat_smul k (banachModel E) hE hR hp y
  rw [← recover_eq_ball k hE hp, ← recover_eq_ball k hE hR y] at h
  exact h

theorem recover_continuous (k : Quantity) (hE : Theory.Models theoryY (banachModel E)) :
    Continuous (recover k : E → ℝ) := by
  suffices LipschitzWith 1 (recover k : E → ℝ) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  norm_num
  have h₁ := recover_triangle k hE (x - y) y
  have h₂ := recover_triangle k hE (y - x) x
  rw [sub_add_cancel] at h₁ h₂
  have hx := recover_le_norm k hE (x - y)
  have hy := recover_le_norm k hE (y - x)
  rw [norm_sub_rev] at hy
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem recover_smul (k : Quantity) (hE : Theory.Models theoryY (banachModel E))
    (a : ℝ) (x : E) : recover k (a • x) = |a| * recover k x := by
  refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
    (p := fun t => recover k (t • x) = |t| * recover k x) a ?_ ?_
  · exact isClosed_eq ((recover_continuous k hE).comp (continuous_id.smul continuous_const))
      (continuous_abs.mul continuous_const)
  · intro r
    exact recover_rat_smul k hE r x

/-- The recovered Hilbert norm and seminorm are both actual seminorms on the
real vector space underlying the Banach model. -/
def recoveredSeminorm (k : Quantity) (hE : Theory.Models theoryY (banachModel E)) :
    Seminorm ℝ E :=
  Seminorm.of (recover k) (recover_triangle k hE) (fun a x => by
    rw [recover_smul k hE, Real.norm_eq_abs])

theorem recover_parallelogram (hE : Theory.Models theoryY (banachModel E)) (x y : E) :
    recover .hilbert (x + y) ^ 2 + recover .hilbert (x - y) ^ 2 =
      2 * (recover .hilbert x ^ 2 + recover .hilbert y ^ 2) := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  obtain ⟨S, hS, hy⟩ := existsBall y
  let a : (banachModel E).Assignment (pairContext R S) :=
    Fin.cons (⟨x, hx⟩ : RationalNormBall E R) (fun _ => ⟨y, hy⟩)
  let H := banachModel E
  have h := parallelogram_of_models H hE hR hS a
  rw [add_div, plusSquareFormula, minusSquareFormula, eval_applyUnary, eval_applyUnary] at h
  change hilbertSquareValue H (R + S) _ + hilbertSquareValue H (R + S) _ =
    2 * (hilbertSquareValue H R (a 0) + hilbertSquareValue H S (a 1)) at h
  have hs (r : ℚ≥0) (hr : 0 < r) (z : RationalNormBall E r) :
      hilbertSquareValue H r z = recover .hilbert z.val ^ 2 := by
    rw [recover_eq_ball .hilbert hE hr z]
    change hilbertSquareValue H r z = (Real.sqrt (hilbertSquareValue H r z)) ^ 2
    exact (Real.sq_sqrt (hilbertSquareValue_nonneg H r hr z)).symm
  rw [hs _ (add_pos hR hS), hs _ (add_pos hR hS), hs R hR, hs S hS] at h
  simpa [sub_eq_add_neg] using h

/-- The original vector space equipped with its recovered Hilbert norm. The
model hypothesis supplies the norm laws without assuming a Hilbert structure. -/
structure HilbertCarrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Theory.Models theoryY (banachModel E)) where
  val : E

namespace HilbertCarrier

variable {hE : Theory.Models theoryY (banachModel E)}

def equiv : HilbertCarrier E hE ≃ E where
  toFun := val
  invFun := HilbertCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (HilbertCarrier E hE) := (equiv (hE := hE)).addCommGroup
instance : Module ℝ (HilbertCarrier E hE) := (equiv (hE := hE)).module ℝ
instance : Norm (HilbertCarrier E hE) := ⟨fun x => recover .hilbert x.val⟩

private def core : NormedSpace.Core ℝ (HilbertCarrier E hE) where
  norm_nonneg x := recover_nonneg .hilbert x.val
  norm_smul a x := by
    change recover .hilbert (a • x.val) = ‖a‖ * recover .hilbert x.val
    rw [recover_smul .hilbert hE, Real.norm_eq_abs]
  norm_triangle x y := recover_triangle .hilbert hE x.val y.val
  norm_eq_zero_iff x := by
    constructor
    · intro hx
      change recover .hilbert x.val = 0 at hx
      have h := (recover_comparisons hE x.val).2.1
      rw [hx, mul_zero] at h
      have hx' := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      exact (equiv (hE := hE)).injective hx'
    · rintro rfl
      exact recover_zero .hilbert hE

instance : NormedAddCommGroup (HilbertCarrier E hE) :=
  NormedAddCommGroup.ofCore core

instance : NormedSpace ℝ (HilbertCarrier E hE) :=
  NormedSpace.ofCore core

instance innerProduct : InnerProductSpace ℝ (HilbertCarrier E hE) :=
  InnerProductSpace.ofNorm ℝ (fun x y : HilbertCarrier E hE => by
    change recover .hilbert (x.val + y.val) * recover .hilbert (x.val + y.val) +
      recover .hilbert (x.val - y.val) * recover .hilbert (x.val - y.val) =
      2 * (recover .hilbert x.val * recover .hilbert x.val +
        recover .hilbert y.val * recover .hilbert y.val)
    simpa only [pow_two] using recover_parallelogram hE x.val y.val)

theorem norm_def (x : HilbertCarrier E hE) : ‖x‖ = recover .hilbert x.val := rfl

/-- The identity of the carriers is a continuous linear equivalence by the
transferred norm comparisons. -/
def continuousLinearEquiv : HilbertCarrier E hE ≃L[ℝ] E :=
  (show HilbertCarrier E hE ≃ₗ[ℝ] E from
    { toEquiv := equiv
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }).toContinuousLinearEquivOfBounds (Real.sqrt 3) 1
        (fun x => (recover_comparisons hE x.val).2.1)
        (fun x => by simpa only [one_mul] using (recover_comparisons hE x).1)

instance complete [CompleteSpace E] : CompleteSpace (HilbertCarrier E hE) :=
  (completeSpace_congr (continuousLinearEquiv (hE := hE)).isUniformEmbedding).mpr inferInstance

end HilbertCarrier

/-- The decoded two-sort polarization is the inner product in the recovered
Hilbert space. -/
theorem hilbertInnerValue_recovered (hE : Theory.Models theoryY (banachModel E))
    {R S : ℚ≥0} (h : 0 < R + S) (a : (banachModel E).Assignment (pairContext R S)) :
    hilbertInnerValue (banachModel E) R S a =
      ⟪(⟨(a 0).val⟩ : HilbertCarrier E hE), ⟨(a 1).val⟩⟫ := by
  let H := banachModel E
  let x : HilbertCarrier E hE := ⟨(a 0).val⟩
  let y : HilbertCarrier E hE := ⟨(a 1).val⟩
  have hs (z : RationalNormBall E (R + S)) :
      ((hilbertSquareFormula (R + S)).realize H (fun _ => z) : ℝ) =
        squareScale (R + S) * recover .hilbert z.val ^ 2 := by
    have hr := recover_eq_ball .hilbert hE h z
    change recover .hilbert z.val = Real.sqrt (hilbertSquareValue H (R + S) z) at hr
    rw [hr, Real.sq_sqrt (hilbertSquareValue_nonneg H _ h z), hilbertSquareValue,
      mul_div_cancel₀ _ (squareScale_pos _ h).ne']
  rw [hilbertInnerValue, plusSquareFormula, minusSquareFormula, eval_applyUnary, eval_applyUnary,
    hs, hs]
  change (squareScale (R + S) * ‖x + y‖ ^ 2 - squareScale (R + S) *
    recover .hilbert ((a 0).val + -(a 1).val) ^ 2) / (4 * squareScale (R + S)) = ⟪x, y⟫
  rw [← sub_eq_add_neg]
  change (squareScale (R + S) * ‖x + y‖ ^ 2 - squareScale (R + S) * ‖x - y‖ ^ 2) /
    (4 * squareScale (R + S)) = ⟪x, y⟫
  rw [norm_add_sq_real, norm_sub_sq_real]
  field_simp [(squareScale_pos _ h).ne']
  ring

/-- The intrinsic distance used for the zero-set argument agrees with the
metric of the recovered Hilbert space on an actual Banach model. -/
theorem hDist_recovered (hE : Theory.Models theoryY (banachModel E))
    (x y : RationalNormBall E 2) :
    hDist (banachModel E) x y =
      ‖(⟨x.val⟩ : HilbertCarrier E hE) - ⟨y.val⟩‖ := by
  rw [hDist, hilbertDifferenceValue, minusSquareFormula, eval_applyUnary]
  let z : RationalNormBall E (2 + 2) :=
    (minusTerm 2 2).realize (banachModel E) (Fin.cons x (fun _ => y))
  change hilbertNormValue (banachModel E) (2 + 2) z = recover .hilbert (x.val - y.val)
  rw [sub_eq_add_neg]
  exact (recover_eq_ball .hilbert hE (by norm_num : (0 : ℚ≥0) < 2 + 2) z).symm

theorem recover_h_Y (x : Y) : recover .hilbert x = ‖x.toHilbert‖ := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  rw [recover_eq_ball .hilbert (Theory.models_completeTheory concreteY) hR
    (⟨x, hx⟩ : RationalNormBall Y R)]
  exact hilbertNormValue_Y R hR ⟨x, hx⟩

theorem recover_q_Y (x : Y) : recover .seminorm x = qSeminorm x.toHilbert := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  rw [recover_eq_ball .seminorm (Theory.models_completeTheory concreteY) hR
    (⟨x, hx⟩ : RationalNormBall Y R)]
  exact qValue_Y R hR ⟨x, hx⟩

end
end YTheoryNIP.IntrinsicFormula
