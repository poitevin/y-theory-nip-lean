import YTheoryNIP.IntrinsicPolarization

/-! Transfer of the norm and seminorm inequalities on bounded sorts. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal

noncomputable section

/-- The two nonnegative intrinsic quantities to which the same norm-law
formulas apply. -/
inductive Quantity
  | hilbert
  | seminorm

def Quantity.formula (k : Quantity) (R : ℚ≥0) : Formula language (fun _ : Fin 1 => R) :=
  match k with
  | .hilbert => hilbertNormFormula R
  | .seminorm => qFormula R

def Quantity.value (k : Quantity) (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) : ℝ :=
  match k with
  | .hilbert => hilbertNormValue M R x
  | .seminorm => qValue M R x

theorem quantity_eval (k : Quantity) (M : Prestructure language)
    (hM : Theory.Models theoryY M) (R : ℚ≥0) (hR : 0 < R) (x : M.Carrier R) :
    ((k.formula R).realize M (fun _ => x) : ℝ) = k.value M R x / ((R : ℝ) + 1) := by
  cases k
  · exact eval_hilbertNormFormula M hM R hR x
  · exact eval_qFormula M hM R hR x

private theorem quantity_atTerm {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (k : Quantity) (M : Prestructure language) (hM : Theory.Models theoryY M)
    (hR : 0 < R) (t : BallTerm Γ R) (a : M.Assignment Γ) :
    ((R : ℝ) + 1) * ((applyUnary (k.formula R) t).realize M a : ℝ) =
      k.value M R (t.realize M a) := by
  rw [eval_applyUnary, quantity_eval k M hM R hR,
    mul_div_cancel₀ _ (by positivity : (R : ℝ) + 1 ≠ 0)]

private def triangleExpression (R S : ℚ≥0) (v : Fin 3 → TruthValue) : ℝ :=
  (((R + S : ℚ≥0) : ℝ) + 1) * (v 0 : ℝ) -
    (((R : ℝ) + 1) * (v 1 : ℝ) + ((S : ℝ) + 1) * (v 2 : ℝ))

private def triangleFormula (k : Quantity) (R S : ℚ≥0) : Formula language (pairContext R S) :=
  composeClamped (triangleExpression R S) (by unfold triangleExpression; fun_prop)
    ![applyUnary (k.formula (R + S)) (plusTerm R S),
      applyUnary (k.formula R) (.variable (.ofIndex 0)),
      applyUnary (k.formula S) (.variable (.ofIndex 1))]

private theorem triangleFormula_eq_zero (k : Quantity) (M : Prestructure language)
    (hM : Theory.Models theoryY M) {R S : ℚ≥0} (hR : 0 < R) (hS : 0 < S)
    (a : M.Assignment (pairContext R S)) :
    (triangleFormula k R S).realize M a = trueValue ↔
      k.value M (R + S) ((plusTerm R S).realize M a) ≤ k.value M R (a 0) + k.value M S (a 1) := by
  rw [triangleFormula, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [triangleExpression, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    quantity_atTerm k M hM (add_pos hR hS), quantity_atTerm k M hM hR,
    quantity_atTerm k M hM hS, Term.realize, sub_nonpos]

/-- Triangle inequalities for the recovered Hilbert norm and seminorm, on
any two positive rational sorts and their sum sort. -/
theorem quantity_triangle (k : Quantity) (M : Prestructure language)
    (hM : Theory.Models theoryY M) {R S : ℚ≥0} (hR : 0 < R) (hS : 0 < S)
    (a : M.Assignment (pairContext R S)) :
    k.value M (R + S) ((plusTerm R S).realize M a) ≤ k.value M R (a 0) + k.value M S (a 1) := by
  apply (triangleFormula_eq_zero k M hM hR hS a).mp
  apply transfer_zero M hM (triangleFormula k R S) _ a
  intro b
  apply (triangleFormula_eq_zero k concreteY (Theory.models_completeTheory concreteY) hR hS b).mpr
  cases k
  · simp only [Quantity.value, hilbertNormValue_Y _ (add_pos hR hS),
      hilbertNormValue_Y R hR, hilbertNormValue_Y S hS]
    exact norm_add_le (b 0).val.toHilbert (b 1).val.toHilbert
  · simp only [Quantity.value, qValue_Y _ (add_pos hR hS), qValue_Y R hR, qValue_Y S hS]
    exact map_add_le_add qSeminorm (b 0).val.toHilbert (b 1).val.toHilbert

private def scaledExpression (a : ℚ) (R : ℚ≥0) (v : Fin 2 → TruthValue) : ℝ :=
  |(((a.nnabs * R : ℚ≥0) : ℝ) + 1) * (v 0 : ℝ) -
    |(a : ℝ)| * (((R : ℝ) + 1) * (v 1 : ℝ))|

private def scaledFormula (k : Quantity) (a : ℚ) (R : ℚ≥0) :
    Formula language (fun _ : Fin 1 => R) :=
  composeClamped (scaledExpression a R) (by unfold scaledExpression; fun_prop)
    ![applyUnary (k.formula (a.nnabs * R)) (smulTerm a (.variable (.ofIndex 0))), k.formula R]

private theorem scaledFormula_eq_zero (k : Quantity) (M : Prestructure language)
    (hM : Theory.Models theoryY M) {R : ℚ≥0} (hR : 0 < R) {a : ℚ}
    (ha : 0 < a.nnabs * R) (x : M.Carrier R) :
    (scaledFormula k a R).realize M (fun _ => x) = trueValue ↔
      k.value M (a.nnabs * R) ((smulTerm a (.variable (.ofIndex 0))).realize M
        (fun _ : Fin 1 => x)) = |(a : ℝ)| * k.value M R x := by
  rw [scaledFormula, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [scaledExpression, Matrix.cons_val_zero, Matrix.cons_val_one,
    quantity_atTerm k M hM ha, quantity_eval k M hM R hR,
    mul_div_cancel₀ _ (show (R : ℝ) + 1 ≠ 0 by positivity), abs_nonpos_iff, sub_eq_zero]

/-- Absolute homogeneity for a nonzero rational scalar on its prescribed
output sort. The zero scalar is handled by the zero sort in Banach models. -/
theorem quantity_rat_smul (k : Quantity) (M : Prestructure language)
    (hM : Theory.Models theoryY M) {R : ℚ≥0} (hR : 0 < R) {a : ℚ} (ha : 0 < a.nnabs * R)
    (x : M.Carrier R) :
    k.value M (a.nnabs * R) ((smulTerm a (.variable (.ofIndex 0))).realize M
      (fun _ : Fin 1 => x)) = |(a : ℝ)| * k.value M R x := by
  apply (scaledFormula_eq_zero k M hM hR ha x).mp
  apply transfer_zero M hM (scaledFormula k a R) _ (fun _ => x)
  intro b
  have hb : b = fun _ => b 0 := by
    funext i
    fin_cases i
    rfl
  rw [hb, scaledFormula_eq_zero k concreteY (Theory.models_completeTheory concreteY) hR ha]
  cases k
  · simp only [Quantity.value, hilbertNormValue_Y _ ha, hilbertNormValue_Y R hR]
    change ‖(a : ℝ) • (b 0).val.toHilbert‖ = _
    rw [norm_smul, Real.norm_eq_abs]
  · simp only [Quantity.value, qValue_Y _ ha, qValue_Y R hR]
    change qSeminorm ((a : ℝ) • (b 0).val.toHilbert) = _
    rw [map_smul_eq_mul, Real.norm_eq_abs]

end
end YTheoryNIP.IntrinsicFormula
