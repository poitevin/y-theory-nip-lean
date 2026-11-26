import YTheoryNIP.IntrinsicMetric
import YTheoryNIP.SignedQuotient

/-! Representative-level formulas for the two quotient predicates. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal RealInnerProductSpace

noncomputable section

private def deltaExpression (v : Fin 2 → TruthValue) : ℝ :=
  min (Real.sqrt ((v 0 : ℝ) / squareScale (2 + 2)))
    (Real.sqrt ((v 1 : ℝ) / squareScale (2 + 2)))

/-- Truncated minimum of the intrinsic distances using the difference and sum. -/
def deltaFormula : Formula language (pairContext 2 2) :=
  composeClamped deltaExpression (by unfold deltaExpression; fun_prop)
    ![minusSquareFormula 2 2, plusSquareFormula 2 2]

private def muExpression (v : Fin 2 → TruthValue) : ℝ :=
  2 * |((v 0 : ℝ) - (v 1 : ℝ)) / (4 * squareScale (2 + 2))|

/-- The incidence formula on signed representatives, using intrinsic polarization. -/
def muFormula : Formula language (pairContext 2 2) :=
  composeClamped muExpression (by unfold muExpression; fun_prop)
    ![plusSquareFormula 2 2, minusSquareFormula 2 2]

theorem eval_deltaFormula (M : Prestructure language) (a : M.Assignment (pairContext 2 2)) :
    (deltaFormula.realize M a : ℝ) =
      min 1 (min (hilbertDifferenceValue M 2 2 a)
        (Real.sqrt ((plusSquareFormula 2 2).realize M a / squareScale (2 + 2)))) := by
  rw [deltaFormula, eval_composeClamped]
  let h := Real.sqrt ((plusSquareFormula 2 2).realize M a / squareScale (2 + 2))
  change min 1 (max 0 (min (hilbertDifferenceValue M 2 2 a) h)) = _
  have hp : 0 ≤ hilbertDifferenceValue M 2 2 a := Real.sqrt_nonneg _
  have hq : 0 ≤ h := Real.sqrt_nonneg _
  rw [max_eq_right (le_min hp hq)]

theorem eval_muFormula (M : Prestructure language) (a : M.Assignment (pairContext 2 2)) :
    (muFormula.realize M a : ℝ) = min 1 (2 * |hilbertInnerValue M 2 2 a|) := by
  rw [muFormula, eval_composeClamped]
  change min 1 (max 0 (2 * |hilbertInnerValue M 2 2 a|)) = _
  rw [max_eq_right (by positivity)]

theorem eval_deltaFormula_concrete (a : concreteY.Assignment (pairContext 2 2)) :
    (deltaFormula.realize concreteY a : ℝ) = min 1
      (min ‖(a 0).val.toHilbert - (a 1).val.toHilbert‖
        ‖(a 0).val.toHilbert + (a 1).val.toHilbert‖) := by
  rw [eval_deltaFormula, hilbertDifferenceValue_Y 2 2 (by norm_num),
    eval_plusSquare_Y 2 2 (by norm_num),
    mul_comm, mul_div_cancel_right₀ _ (squareScale_pos _ (by norm_num : 0 < (2 + 2 : ℚ≥0))).ne',
    Real.sqrt_sq (norm_nonneg _)]

theorem eval_muFormula_concrete (a : concreteY.Assignment (pairContext 2 2)) :
    (muFormula.realize concreteY a : ℝ) =
      min 1 (2 * |⟪(a 0).val.toHilbert, (a 1).val.toHilbert⟫|) := by
  rw [eval_muFormula, hilbertInnerValue_Y 2 2 (by norm_num)]

theorem eval_deltaFormula_Y (e f : SignedQuotient.SignedVector) :
    (deltaFormula.realize concreteY
      (Fin.cons (⟨e.val, by exact_mod_cast SignedQuotient.norm_signedVector_le_two e⟩ :
        RationalNormBall Y 2) (fun _ => ⟨f.val, by
          exact_mod_cast SignedQuotient.norm_signedVector_le_two f⟩)) : ℝ) =
      SignedQuotient.delta (Quotient.mk SignedQuotient.signSetoid e)
        (Quotient.mk SignedQuotient.signSetoid f) := by
  rw [eval_deltaFormula_concrete, SignedQuotient.delta_mk]
  rfl

theorem eval_muFormula_Y (e f : SignedQuotient.SignedVector) :
    (muFormula.realize concreteY
      (Fin.cons (⟨e.val, by exact_mod_cast SignedQuotient.norm_signedVector_le_two e⟩ :
        RationalNormBall Y 2) (fun _ => ⟨f.val, by
          exact_mod_cast SignedQuotient.norm_signedVector_le_two f⟩)) : ℝ) =
      SignedQuotient.mu (Quotient.mk SignedQuotient.signSetoid e)
        (Quotient.mk SignedQuotient.signSetoid f) := by
  rw [eval_muFormula_concrete, SignedQuotient.mu_mk]
  rfl

end
end YTheoryNIP.IntrinsicFormula
