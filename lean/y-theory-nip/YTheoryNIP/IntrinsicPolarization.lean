import YTheoryNIP.IntrinsicComparison

/-! Polarization on pairs of bounded sorts. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal RealInnerProductSpace

noncomputable section

/-- The context for a pair of points on potentially different rational sorts. -/
def pairContext (R S : ℚ≥0) : Context language 2 :=
  Context.cons R (fun _ : Fin 1 => S)

def plusTerm (R S : ℚ≥0) : BallTerm (pairContext R S) (R + S) :=
  addTerm (.variable (.ofIndex 0)) (.variable (.ofIndex 1))

def minusTerm (R S : ℚ≥0) : BallTerm (pairContext R S) (R + S) :=
  addTerm (.variable (.ofIndex 0)) (negTerm (.variable (.ofIndex 1)))

/-- Squared Hilbert predicates applied to the sum and difference terms. -/
def plusSquareFormula (R S : ℚ≥0) : Formula language (pairContext R S) :=
  applyUnary (hilbertSquareFormula (R + S)) (plusTerm R S)

def minusSquareFormula (R S : ℚ≥0) : Formula language (pairContext R S) :=
  applyUnary (hilbertSquareFormula (R + S)) (minusTerm R S)

def hilbertDifferenceValue (M : Prestructure language) (R S : ℚ≥0)
    (a : M.Assignment (pairContext R S)) : ℝ :=
  Real.sqrt ((minusSquareFormula R S).realize M a / squareScale (R + S))

def hilbertInnerValue (M : Prestructure language) (R S : ℚ≥0)
    (a : M.Assignment (pairContext R S)) : ℝ :=
  (((plusSquareFormula R S).realize M a : ℝ) -
    ((minusSquareFormula R S).realize M a : ℝ)) / (4 * squareScale (R + S))

theorem eval_plusSquare_Y (R S : ℚ≥0) (h : 0 < R + S)
    (a : concreteY.Assignment (pairContext R S)) :
    ((plusSquareFormula R S).realize concreteY a : ℝ) =
      squareScale (R + S) * ‖(a 0).val.toHilbert + (a 1).val.toHilbert‖ ^ 2 := by
  rw [plusSquareFormula, eval_applyUnary, eval_hilbertSquareFormula_Y _ h]
  rfl

private theorem eval_minusSquare_Y (R S : ℚ≥0) (h : 0 < R + S)
    (a : concreteY.Assignment (pairContext R S)) :
    ((minusSquareFormula R S).realize concreteY a : ℝ) =
      squareScale (R + S) * ‖(a 0).val.toHilbert - (a 1).val.toHilbert‖ ^ 2 := by
  rw [minusSquareFormula, eval_applyUnary, eval_hilbertSquareFormula_Y _ h, sub_eq_add_neg]
  rfl

theorem hilbertDifferenceValue_Y (R S : ℚ≥0) (h : 0 < R + S)
    (a : concreteY.Assignment (pairContext R S)) :
    hilbertDifferenceValue concreteY R S a =
      ‖(a 0).val.toHilbert - (a 1).val.toHilbert‖ := by
  rw [hilbertDifferenceValue, eval_minusSquare_Y R S h,
    mul_comm, mul_div_cancel_right₀ _ (squareScale_pos _ h).ne',
    Real.sqrt_sq (norm_nonneg _)]

theorem hilbertInnerValue_Y (R S : ℚ≥0) (h : 0 < R + S)
    (a : concreteY.Assignment (pairContext R S)) :
    hilbertInnerValue concreteY R S a =
      ⟪(a 0).val.toHilbert, (a 1).val.toHilbert⟫ := by
  rw [hilbertInnerValue, eval_plusSquare_Y R S h, eval_minusSquare_Y R S h,
    norm_add_sq_real, norm_sub_sq_real]
  field_simp [(squareScale_pos _ h).ne']
  ring

private def parallelogramExpression (R S : ℚ≥0) (v : Fin 4 → TruthValue) : ℝ :=
  |((v 0 : ℝ) + (v 1 : ℝ)) / squareScale (R + S) -
    2 * ((v 2 : ℝ) / squareScale R + (v 3 : ℝ) / squareScale S)|

private def parallelogramFormula (R S : ℚ≥0) : Formula language (pairContext R S) :=
  composeClamped (parallelogramExpression R S) (by unfold parallelogramExpression; fun_prop)
    ![plusSquareFormula R S, minusSquareFormula R S,
      applyUnary (hilbertSquareFormula R) (.variable (.ofIndex 0)),
      applyUnary (hilbertSquareFormula S) (.variable (.ofIndex 1))]

private theorem eval_parallelogramFormula_eq_zero (M : Prestructure language)
    (R S : ℚ≥0) (a : M.Assignment (pairContext R S)) :
    (parallelogramFormula R S).realize M a = trueValue ↔
      (((plusSquareFormula R S).realize M a : ℝ) +
        ((minusSquareFormula R S).realize M a : ℝ)) / squareScale (R + S) =
      2 * (hilbertSquareValue M R (a 0) + hilbertSquareValue M S (a 1)) := by
  rw [parallelogramFormula, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [parallelogramExpression, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    eval_applyUnary, Term.realize, hilbertSquareValue, abs_nonpos_iff, sub_eq_zero]

/-- The parallelogram identity transfers on any pair of positive rational ball
sorts, with the sum and difference in their prescribed sum sort. -/
theorem parallelogram_of_models (M : Prestructure language) (hM : Theory.Models theoryY M)
    {R S : ℚ≥0} (hR : 0 < R) (hS : 0 < S) (a : M.Assignment (pairContext R S)) :
    (((plusSquareFormula R S).realize M a : ℝ) +
      ((minusSquareFormula R S).realize M a : ℝ)) / squareScale (R + S) =
    2 * (hilbertSquareValue M R (a 0) + hilbertSquareValue M S (a 1)) := by
  apply (eval_parallelogramFormula_eq_zero M R S a).mp
  apply transfer_zero M hM (parallelogramFormula R S) _ a
  intro b
  apply (eval_parallelogramFormula_eq_zero concreteY R S b).mpr
  have h : 0 < R + S := add_pos hR hS
  rw [eval_plusSquare_Y R S h, eval_minusSquare_Y R S h,
    hilbertSquareValue_Y R hR, hilbertSquareValue_Y S hS, ← mul_add,
    mul_comm (squareScale (R + S)), mul_div_cancel_right₀ _ (squareScale_pos _ h).ne',
    norm_add_sq_real, norm_sub_sq_real]
  ring

/-- A parameter-free bounded encoding of polarization on two rational sorts. -/
def hilbertInnerFormula (R S : ℚ≥0) : Formula language (pairContext R S) :=
  composeClamped (fun (v : Fin 2 → TruthValue) => (1 + (v 0 : ℝ) - (v 1 : ℝ)) / 2)
    (by fun_prop) ![plusSquareFormula R S, minusSquareFormula R S]

theorem eval_hilbertInnerFormula (M : Prestructure language) (R S : ℚ≥0)
    (a : M.Assignment (pairContext R S)) :
    (2 * ((hilbertInnerFormula R S).realize M a : ℝ) - 1) /
      (4 * squareScale (R + S)) = hilbertInnerValue M R S a := by
  rw [hilbertInnerFormula, eval_composeClamped]
  let p := (plusSquareFormula R S).realize M a
  let q := (minusSquareFormula R S).realize M a
  change (2 * min 1 (max 0 ((1 + (p : ℝ) - (q : ℝ)) / 2)) - 1) / _ =
    ((p : ℝ) - (q : ℝ)) / _
  rw [max_eq_right (by linarith [p.property.1, q.property.2]),
    min_eq_right (by linarith [p.property.2, q.property.1])]
  congr 1
  ring

end
end YTheoryNIP.IntrinsicFormula
