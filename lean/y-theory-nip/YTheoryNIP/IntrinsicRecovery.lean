import YTheoryNIP.IntrinsicGeometry
import YTheoryNIP.IntrinsicFormula

/-! The evaluation of the intrinsic Hilbert predicate on the concrete model. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph IntrinsicGeometry
open scoped NNReal RealInnerProductSpace

noncomputable section

theorem step_real (R : ℚ≥0) : ((step R : ℚ) : ℝ) = 1 / (4 * (R : ℝ)) := by
  norm_cast

/-- The scale used to keep the symmetric difference in the unit interval. -/
def squareScale (R : ℚ≥0) : ℝ := (((step R : ℚ) : ℝ) ^ 2) / 16

theorem squareScale_pos (R : ℚ≥0) (hR : 0 < R) : 0 < squareScale R := by
  have h : (0 : ℝ) < R := by exact_mod_cast hR
  unfold squareScale
  rw [step_real]
  positivity

/-- Convert an infimum of nonnegative second differences to the normalized ball formula. -/
theorem eval_hilbertSquareFormula_of_inf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℚ≥0) (hR : 0 < R)
    (x : RationalNormBall E R) (v : ℝ)
    (hlower : ∀ z : RationalNormBall E 3,
      0 ≤ secondDifference (fun y : E => ‖y‖) (step R : ℝ) z.val x.val)
    (hinf : (⨅ z : RationalNormBall E 3,
      secondDifference (fun y : E => ‖y‖) (1 / (4 * (R : ℝ))) z.val x.val) = v) :
    ((hilbertSquareFormula R).realize (standardRationalBanachBallStructure (E := E)).toPrestructure (fun _ => x) : ℝ) =
      squareScale R * v := by
  let t : ℝ := (step R : ℝ)
  let f (z : RationalNormBall E 3) := secondDifference (fun y : E => ‖y‖) t z.val x.val
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have ht : 0 < t := by dsimp [t]; rw [step_real]; positivity
  have htx : t * (R : ℝ) = 1 / 4 := by dsimp [t]; rw [step_real]; field_simp
  have hnorm (z : RationalNormBall E 3) : ‖(z.val : E)‖ ≤ 3 := by
    exact_mod_cast z.property
  have hsmul : ‖t • x.val‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← htx]
    exact mul_le_mul_of_nonneg_left x.property ht.le
  have hformula (z : RationalNormBall E 3) :
      min 1 (max 0 ((‖z.val + t • x.val‖ ^ 2 + ‖z.val - t • x.val‖ ^ 2 -
        2 * ‖z.val‖ ^ 2) / 32)) = squareScale R * f z := by
    have heq : (‖z.val + t • x.val‖ ^ 2 + ‖z.val - t • x.val‖ ^ 2 -
        2 * ‖z.val‖ ^ 2) / 32 = squareScale R * f z := by
      change _ = (t ^ 2 / 16) * (_ / (2 * t ^ 2))
      field_simp [ht.ne']
      ring
    have h₁ : ‖z.val + t • x.val‖ ≤ 13 / 4 := by
      linarith [norm_add_le z.val (t • x.val), hnorm z]
    have h₂ : ‖z.val - t • x.val‖ ≤ 13 / 4 := by
      linarith [norm_sub_le z.val (t • x.val), hnorm z]
    have hbound : (‖z.val + t • x.val‖ ^ 2 + ‖z.val - t • x.val‖ ^ 2 -
        2 * ‖z.val‖ ^ 2) / 32 ≤ 1 := by
      have hp := (sq_le_sq₀ (norm_nonneg (z.val + t • x.val)) (by norm_num)).2 h₁
      have hm := (sq_le_sq₀ (norm_nonneg (z.val - t • x.val)) (by norm_num)).2 h₂
      nlinarith [sq_nonneg ‖z.val‖]
    rw [max_eq_right (heq.symm ▸ mul_nonneg (squareScale_pos R hR).le
      (hlower z)), min_eq_right hbound, heq]
  have hb : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact hlower z⟩
  letI : Nonempty (RationalNormBall E 3) := ⟨rationalBallZero 3⟩
  have hi : (⨅ z, f z) = v := by
    dsimp only [f, t]
    rw [step_real]
    exact hinf
  rw [eval_hilbertSquareFormula]
  simp_rw [show (step R : ℝ) = t from rfl, hformula]
  have hmap := (OrderIso.mulLeft₀ (squareScale R) (squareScale_pos R hR)).map_ciInf hb
  change squareScale R * (⨅ z, f z) = ⨅ z, squareScale R * f z at hmap
  rw [← hmap, hi]

/-- On the concrete structure the parameter-free formula recovers the squared
Hilbert norm, after undoing the specified scalar normalization. -/
theorem eval_hilbertSquareFormula_Y (R : ℚ≥0) (hR : 0 < R)
    (x : RationalNormBall Y R) :
    ((hilbertSquareFormula R).realize concreteY (fun _ => x) : ℝ) =
      squareScale R * ‖x.val.toHilbert‖ ^ 2 := by
  apply eval_hilbertSquareFormula_of_inf R hR x
  · intro z
    have ht : 0 < (step R : ℝ) := by rw [step_real]; positivity
    exact (sq_nonneg _).trans (le_secondDifference_Y ht.ne' z.val x.val)
  · exact inf_secondDifference_Y (by exact_mod_cast hR) x.val x.property

end
end YTheoryNIP.IntrinsicFormula
