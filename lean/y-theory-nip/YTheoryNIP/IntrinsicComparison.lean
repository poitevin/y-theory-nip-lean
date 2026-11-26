import YTheoryNIP.IntrinsicRecovery

/-! Bounded-sort intrinsic norm predicates and their comparisons. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal

noncomputable section

/-- Read the Banach norm from distance to the zero term. -/
def banachNormValue (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) : ℝ :=
  boundary R * ((banachNormFormula R).realize M (fun _ => x) : ℝ)

/-- Undo the normalization of the symmetric second difference. -/
def hilbertSquareValue (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) : ℝ :=
  ((hilbertSquareFormula R).realize M (fun _ => x) : ℝ) / squareScale R

def hilbertNormValue (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) : ℝ :=
  Real.sqrt (hilbertSquareValue M R x)

def qValue (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) : ℝ :=
  Real.sqrt (max 0 (banachNormValue M R x ^ 2 - hilbertSquareValue M R x))

theorem banachNormValue_Y (R : ℚ≥0) (x : RationalNormBall Y R) :
    banachNormValue concreteY R x = ‖x.val‖ := by
  rw [banachNormValue, eval_banachNormFormula, mul_div_cancel₀ _ (boundary_pos R).ne']

theorem hilbertSquareValue_Y (R : ℚ≥0) (hR : 0 < R) (x : RationalNormBall Y R) :
    hilbertSquareValue concreteY R x = ‖x.val.toHilbert‖ ^ 2 := by
  rw [hilbertSquareValue, eval_hilbertSquareFormula_Y R hR,
    mul_comm, mul_div_cancel_right₀ _ (squareScale_pos R hR).ne']

theorem hilbertNormValue_Y (R : ℚ≥0) (hR : 0 < R) (x : RationalNormBall Y R) :
    hilbertNormValue concreteY R x = ‖x.val.toHilbert‖ := by
  rw [hilbertNormValue, hilbertSquareValue_Y R hR, Real.sqrt_sq (norm_nonneg _)]

theorem qValue_Y (R : ℚ≥0) (hR : 0 < R) (x : RationalNormBall Y R) :
    qValue concreteY R x = qSeminorm x.val.toHilbert := by
  rw [qValue, banachNormValue_Y, hilbertSquareValue_Y R hR, Y.norm_def, yNorm,
    NormFormula.augmentedNorm_sq, add_sub_cancel_left,
    max_eq_right (sq_nonneg _), Real.sqrt_sq (apply_nonneg qSeminorm _)]

private def comparisonExpression (R : ℚ≥0) (v : Fin 2 → TruthValue) : ℝ :=
  let N := boundary R * (v 0 : ℝ)
  let hsq := (v 1 : ℝ) / squareScale R
  let h := Real.sqrt hsq
  let q := Real.sqrt (max 0 (N ^ 2 - hsq))
  max (max (N - (R : ℝ)) (h - N))
    (max (N - Real.sqrt 3 * h) (q - Real.sqrt 2 * h))

private def comparisonFormula (R : ℚ≥0) : Formula language (fun _ : Fin 1 => R) :=
  composeClamped (comparisonExpression R) (by unfold comparisonExpression; fun_prop)
    ![banachNormFormula R, hilbertSquareFormula R]

private theorem comparisonFormula_eq_zero (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) :
    (comparisonFormula R).realize M (fun _ => x) = trueValue ↔
      (banachNormValue M R x ≤ R ∧ hilbertNormValue M R x ≤ banachNormValue M R x) ∧
      (banachNormValue M R x ≤ Real.sqrt 3 * hilbertNormValue M R x ∧
        qValue M R x ≤ Real.sqrt 2 * hilbertNormValue M R x) := by
  rw [comparisonFormula, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [comparisonExpression, Matrix.cons_val_zero, Matrix.cons_val_one, max_le_iff,
    sub_nonpos, banachNormValue, hilbertNormValue, hilbertSquareValue, qValue]

/-- The norm comparisons of Lemma 3.1 transfer on each positive rational sort. -/
theorem norm_comparisons_of_models (M : Prestructure language) (hM : Theory.Models theoryY M)
    (R : ℚ≥0) (hR : 0 < R) (x : M.Carrier R) :
    (banachNormValue M R x ≤ R ∧ hilbertNormValue M R x ≤ banachNormValue M R x) ∧
    (banachNormValue M R x ≤ Real.sqrt 3 * hilbertNormValue M R x ∧
      qValue M R x ≤ Real.sqrt 2 * hilbertNormValue M R x) := by
  apply (comparisonFormula_eq_zero M R x).mp
  refine transfer_zero M hM (comparisonFormula R) ?_ (fun _ => x)
  intro a
  let y : RationalNormBall Y R := a 0
  have ha : a = fun _ => y := by
    funext i
    fin_cases i
    rfl
  rw [ha, comparisonFormula_eq_zero, banachNormValue_Y, hilbertNormValue_Y R hR, qValue_Y R hR]
  exact ⟨⟨y.property, Y.hilbert_norm_le_norm y.val⟩,
    ⟨Y.norm_le_sqrtThree_mul_hilbert_norm y.val, qSeminorm_le_sqrtTwo_mul_norm y.val.toHilbert⟩⟩

/-- The intrinsic norm and seminorm values reconstruct the Banach norm in each
positive rational ball of every model. -/
theorem norm_square_decomposition_of_models (M : Prestructure language)
    (hM : Theory.Models theoryY M) (R : ℚ≥0) (hR : 0 < R) (x : M.Carrier R) :
    banachNormValue M R x ^ 2 = hilbertNormValue M R x ^ 2 + qValue M R x ^ 2 := by
  have hs0 : 0 ≤ hilbertSquareValue M R x :=
    div_nonneg ((hilbertSquareFormula R).realize M _).property.1 (squareScale_pos R hR).le
  have hs : hilbertNormValue M R x ^ 2 = hilbertSquareValue M R x := Real.sq_sqrt hs0
  have hn : 0 ≤ banachNormValue M R x :=
    mul_nonneg (boundary_pos R).le ((banachNormFormula R).realize M _).property.1
  have hh : hilbertNormValue M R x ≤ banachNormValue M R x :=
    (norm_comparisons_of_models M hM R hR x).1.2
  have hd : 0 ≤ banachNormValue M R x ^ 2 - hilbertSquareValue M R x := by
    rw [← hs]
    exact sub_nonneg.mpr ((sq_le_sq₀ (Real.sqrt_nonneg _) hn).2 hh)
  have hq : qValue M R x ^ 2 = banachNormValue M R x ^ 2 - hilbertSquareValue M R x := by
    rw [qValue, max_eq_right hd, Real.sq_sqrt hd]
  rw [hs, hq]
  ring

/-- The pure-language inclusion applied to a point of a smaller ball. -/
def includePoint (M : Prestructure language) {R S : ℚ≥0} (h : R ≤ S) (x : M.Carrier R) :
    M.Carrier S :=
  (inclusionTerm (Γ := fun _ : Fin 1 => R) h (.variable (.ofIndex 0))).realize M (fun _ => x)

private def coherenceExpression (R S : ℚ≥0) (v : Fin 2 → TruthValue) : ℝ :=
  |(v 0 : ℝ) / squareScale R - (v 1 : ℝ) / squareScale S|

private def coherenceFormula {R S : ℚ≥0} (h : R ≤ S) :
    Formula language (fun _ : Fin 1 => R) :=
  composeClamped (coherenceExpression R S) (by unfold coherenceExpression; fun_prop)
    ![hilbertSquareFormula R, applyUnary (hilbertSquareFormula S)
      (inclusionTerm h (.variable (.ofIndex 0)))]

private theorem coherenceFormula_eq_zero (M : Prestructure language) {R S : ℚ≥0}
    (h : R ≤ S) (x : M.Carrier R) :
    (coherenceFormula h).realize M (fun _ => x) = trueValue ↔
      hilbertSquareValue M R x = hilbertSquareValue M S (includePoint M h x) := by
  rw [coherenceFormula, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [coherenceExpression, Matrix.cons_val_zero, Matrix.cons_val_one, eval_applyUnary,
    includePoint, hilbertSquareValue, abs_nonpos_iff, sub_eq_zero]

/-- The recovered squared Hilbert predicate is coherent under ball inclusion. -/
theorem hilbertSquareValue_inclusion (M : Prestructure language) (hM : Theory.Models theoryY M)
    {R S : ℚ≥0} (hR : 0 < R) (h : R ≤ S) (x : M.Carrier R) :
    hilbertSquareValue M R x = hilbertSquareValue M S (includePoint M h x) := by
  apply (coherenceFormula_eq_zero M h x).mp
  apply transfer_zero M hM (coherenceFormula h) _ (fun _ => x)
  intro a
  have ha : a = fun _ => a 0 := by
    funext i
    fin_cases i
    rfl
  rw [ha, coherenceFormula_eq_zero, hilbertSquareValue_Y R hR,
    hilbertSquareValue_Y S (hR.trans_le h)]
  rfl

/-- The Hilbert norm on the positive rational sort, normalized by `R+1`. -/
def hilbertNormFormula (R : ℚ≥0) : Formula language (fun _ : Fin 1 => R) :=
  composeClamped (fun (v : Fin 1 → TruthValue) =>
    Real.sqrt ((v 0 : ℝ) / squareScale R) / ((R : ℝ) + 1))
    (by fun_prop) (fun _ => hilbertSquareFormula R)

/-- The recovered seminorm on the positive rational sort, normalized by `R+1`. -/
def qFormula (R : ℚ≥0) : Formula language (fun _ : Fin 1 => R) :=
  composeClamped (fun (v : Fin 2 → TruthValue) =>
    Real.sqrt (max 0 ((boundary R * (v 0 : ℝ)) ^ 2 - (v 1 : ℝ) / squareScale R)) /
      ((R : ℝ) + 1)) (by fun_prop)
    ![banachNormFormula R, hilbertSquareFormula R]

private theorem clamp_normalized {v R : ℝ} (hv : 0 ≤ v) (hR : 0 ≤ R) (h : v ≤ R) :
    (encode (v / (R + 1)) : ℝ) = v / (R + 1) := by
  change min 1 (max 0 (v / (R + 1))) = v / (R + 1)
  have hp : 0 < R + 1 := by linarith
  rw [max_eq_right (div_nonneg hv hp.le), min_eq_right ((div_le_one₀ hp).2 (by linarith))]

theorem eval_hilbertNormFormula (M : Prestructure language) (hM : Theory.Models theoryY M)
    (R : ℚ≥0) (hR : 0 < R) (x : M.Carrier R) :
    (hilbertNormFormula R |>.realize M (fun _ => x) : ℝ) =
      hilbertNormValue M R x / ((R : ℝ) + 1) := by
  rw [hilbertNormFormula, eval_composeClamped]
  have h := (norm_comparisons_of_models M hM R hR x).1
  exact clamp_normalized (Real.sqrt_nonneg _) (by positivity) (h.2.trans h.1)

theorem eval_qFormula (M : Prestructure language) (hM : Theory.Models theoryY M)
    (R : ℚ≥0) (hR : 0 < R) (x : M.Carrier R) :
    (qFormula R |>.realize M (fun _ => x) : ℝ) =
      qValue M R x / ((R : ℝ) + 1) := by
  rw [qFormula, eval_composeClamped]
  have hb : 0 ≤ banachNormValue M R x :=
    mul_nonneg (boundary_pos R).le ((banachNormFormula R).realize M _).property.1
  have hq : 0 ≤ qValue M R x := Real.sqrt_nonneg _
  have hp := norm_square_decomposition_of_models M hM R hR x
  have hle : qValue M R x ≤ banachNormValue M R x :=
    (sq_le_sq₀ hq hb).1 (by nlinarith [sq_nonneg (hilbertNormValue M R x)])
  exact clamp_normalized hq (by positivity) (hle.trans
    (norm_comparisons_of_models M hM R hR x).1.1)

end
end YTheoryNIP.IntrinsicFormula
