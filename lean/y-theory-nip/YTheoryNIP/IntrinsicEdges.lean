import YTheoryNIP.IntrinsicPolarization
import YTheoryNIP.ConcreteEdgeDistance

/-! The parameter-free signed-vector distance expression and its universal identities. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal

noncomputable section

/-- Equation (13) decoded as a real-valued expression on the sort `B₂`. -/
def edgeValue (M : Prestructure language) (x : M.Carrier (2 : ℚ≥0)) : ℝ :=
  Real.sqrt (max 0 (hilbertSquareValue M 2 x + 1 - Real.sqrt 2 * qValue M 2 x))

private def edgeExpression (v : Fin 2 → TruthValue) : ℝ :=
  let N := boundary 2 * (v 0 : ℝ)
  let hsq := (v 1 : ℝ) / squareScale 2
  let q := Real.sqrt (max 0 (N ^ 2 - hsq))
  Real.sqrt (max 0 (hsq + 1 - Real.sqrt 2 * q)) / 3

/-- The bounded predicate for (13) on the original Banach-ball sort. -/
def edgeFormula : Formula language (fun _ : Fin 1 => (2 : ℚ≥0)) :=
  composeClamped edgeExpression (by unfold edgeExpression; fun_prop)
    ![banachNormFormula 2, hilbertSquareFormula 2]

theorem edgeValue_Y (x : RationalNormBall Y 2) :
    edgeValue concreteY x = ConcreteEdgeDistance.edgeDistance x.val.toHilbert := by
  rw [edgeValue, hilbertSquareValue_Y 2 (by norm_num), qValue_Y 2 (by norm_num)]
  rfl

theorem edgeValue_Y_zero_iff (x : RationalNormBall Y 2) :
    edgeValue concreteY x = 0 ↔ ∃ e : SignedQuotient.SignedVector, e.val = x.val := by
  rw [edgeValue_Y, ConcreteEdgeDistance.edgeDistance_eq_zero_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, Y.ext he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, congrArg Y.toHilbert he⟩

theorem hilbertSquareValue_nonneg (M : Prestructure language) (R : ℚ≥0) (hR : 0 < R)
    (x : M.Carrier R) : 0 ≤ hilbertSquareValue M R x :=
  div_nonneg ((hilbertSquareFormula R).realize M _).property.1 (squareScale_pos R hR).le

theorem eval_edgeFormula (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x : M.Carrier (2 : ℚ≥0)) :
    (edgeFormula.realize M (fun _ => x) : ℝ) = edgeValue M x / 3 := by
  have hR : (0 : ℚ≥0) < 2 := by norm_num
  have hsq : hilbertNormValue M 2 x ^ 2 = hilbertSquareValue M 2 x :=
    Real.sq_sqrt (hilbertSquareValue_nonneg M 2 hR x)
  obtain ⟨⟨hN, hH⟩, _⟩ := norm_comparisons_of_models M hM 2 hR x
  have hs : hilbertSquareValue M 2 x ≤ 4 := by
    have h := hH.trans hN
    change hilbertNormValue M 2 x ≤ (2 : ℝ) at h
    have hsq' : hilbertNormValue M 2 x ^ 2 ≤ (2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).2 h
    rw [hsq] at hsq'
    norm_num at hsq' ⊢
    exact hsq'
  rw [edgeFormula, eval_composeClamped]
  change min 1 (max 0 (edgeValue M x / 3)) = edgeValue M x / 3
  have hb : edgeValue M x ≤ 3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, max_le (by norm_num) ?_⟩
    linarith [mul_nonneg (Real.sqrt_nonneg 2)
      (show 0 ≤ qValue M 2 x from Real.sqrt_nonneg _)]
  have hd : 0 ≤ edgeValue M x := Real.sqrt_nonneg _
  rw [max_eq_right (div_nonneg hd (by norm_num))]
  exact min_eq_right (by linarith)

theorem unit_of_edge_zero (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x : M.Carrier (2 : ℚ≥0)) (hx : edgeValue M x = 0) :
    hilbertNormValue M 2 x = 1 := by
  have hR : (0 : ℚ≥0) < 2 := by norm_num
  have hsq : hilbertNormValue M 2 x ^ 2 = hilbertSquareValue M 2 x :=
    Real.sq_sqrt (hilbertSquareValue_nonneg M 2 hR x)
  have hq := (norm_comparisons_of_models M hM 2 hR x).2.2
  have h := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg 2)
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hc : hilbertSquareValue M 2 x + 1 - Real.sqrt 2 * qValue M 2 x ≤ 0 := by
    have h' := congrArg (fun a : ℝ => a ^ 2) hx
    simp only [edgeValue, Real.sq_sqrt (le_max_left _ _), zero_pow (by decide : 2 ≠ 0)] at h'
    exact (le_max_right _ _).trans_eq h'
  nlinarith [sq_nonneg (hilbertNormValue M 2 x - 1)]

private def firstEdge : Formula language (pairContext 2 2) :=
  applyUnary edgeFormula (.variable (.ofIndex 0))

private def secondEdge : Formula language (pairContext 2 2) :=
  applyUnary edgeFormula (.variable (.ofIndex 1))

private theorem eval_firstEdge (M : Prestructure language) (hM : Theory.Models theoryY M)
    (a : M.Assignment (pairContext 2 2)) :
    (firstEdge.realize M a : ℝ) = edgeValue M (a 0) / 3 := by
  rw [firstEdge, eval_applyUnary]
  exact eval_edgeFormula M hM (a 0)

private theorem eval_secondEdge (M : Prestructure language) (hM : Theory.Models theoryY M)
    (a : M.Assignment (pairContext 2 2)) :
    (secondEdge.realize M a : ℝ) = edgeValue M (a 1) / 3 := by
  rw [secondEdge, eval_applyUnary]
  exact eval_edgeFormula M hM (a 1)

private def lipschitzExpression (v : Fin 3 → TruthValue) : ℝ :=
  |3 * (v 0 : ℝ) - 3 * (v 1 : ℝ)| - Real.sqrt ((v 2 : ℝ) / squareScale (2 + 2))

private def lipschitzFormula : Formula language (pairContext 2 2) :=
  composeClamped lipschitzExpression (by unfold lipschitzExpression; fun_prop)
    ![firstEdge, secondEdge, minusSquareFormula 2 2]

private theorem lipschitzFormula_eq_zero (M : Prestructure language)
    (hM : Theory.Models theoryY M) (a : M.Assignment (pairContext 2 2)) :
    lipschitzFormula.realize M a = trueValue ↔
      |edgeValue M (a 0) - edgeValue M (a 1)| ≤ hilbertDifferenceValue M 2 2 a := by
  rw [lipschitzFormula, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [lipschitzExpression, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    eval_firstEdge M hM, eval_secondEdge M hM, hilbertDifferenceValue, sub_nonpos]
  ring_nf

/-- The Lipschitz identity of Lemma 3.2 on every model, expressed in terms of
the two intrinsic formulas on the original ball sorts. -/
theorem edge_lipschitz_of_models (M : Prestructure language) (hM : Theory.Models theoryY M)
    (a : M.Assignment (pairContext 2 2)) :
    |edgeValue M (a 0) - edgeValue M (a 1)| ≤ hilbertDifferenceValue M 2 2 a := by
  apply (lipschitzFormula_eq_zero M hM a).mp
  apply transfer_zero M hM lipschitzFormula _ a
  intro b
  apply (lipschitzFormula_eq_zero concreteY (Theory.models_completeTheory concreteY) b).mpr
  rw [edgeValue_Y, edgeValue_Y, hilbertDifferenceValue_Y 2 2 (by norm_num)]
  simpa [dist_eq_norm] using ConcreteEdgeDistance.distance_lipschitz
    (b 0).val.toHilbert (b 1).val.toHilbert

private def witnessExpression (v : Fin 3 → TruthValue) : ℝ :=
  max (3 * (v 0 : ℝ)) |Real.sqrt ((v 2 : ℝ) / squareScale (2 + 2)) - 3 * (v 1 : ℝ)|

private def witnessFormula : Formula language (pairContext 2 2) :=
  composeClamped witnessExpression (by unfold witnessExpression; fun_prop)
    ![firstEdge, secondEdge, minusSquareFormula 2 2]

private theorem eval_witnessFormula (M : Prestructure language)
    (hM : Theory.Models theoryY M) (a : M.Assignment (pairContext 2 2)) :
    witnessFormula.realize M a = encode
      (max (edgeValue M (a 0))
        |hilbertDifferenceValue M 2 2 a - edgeValue M (a 1)|) := by
  rw [witnessFormula, eval_composeClamped]
  simp only [witnessExpression, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    eval_firstEdge M hM, eval_secondEdge M hM, hilbertDifferenceValue]
  rw [show (3 : ℝ) * (edgeValue M (a 0) / 3) = edgeValue M (a 0) by ring,
    show (3 : ℝ) * (edgeValue M (a 1) / 3) = edgeValue M (a 1) by ring]

/-- The approximate-nearest-point identity of Lemma 3.2, transferred as a
universally quantified zero condition on the `B₂` sort. -/
theorem edge_approximate_of_models (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x : M.Carrier (2 : ℚ≥0)) :
    (Formula.iInf (2 : ℚ≥0) witnessFormula).realize M (fun _ => x) = trueValue := by
  refine transfer_zero M hM (.iInf (2 : ℚ≥0) witnessFormula) ?_ (fun _ => x)
  intro a
  apply Subtype.ext
  apply le_antisymm _ (by exact (Formula.realize concreteY
    (.iInf (2 : ℚ≥0) witnessFormula) a).property.1)
  change (↑(⨅ z : concreteY.Carrier (2 : ℚ≥0),
    witnessFormula.realize concreteY (Fin.cons z a)) : ℝ) ≤ 0
  apply le_of_forall_pos_le_add
  intro ε hε
  let x' : RationalNormBall Y 2 := a 0
  obtain ⟨e, he⟩ := ConcreteEdgeDistance.exists_signed_nearest_approx x'.val.toHilbert hε
  let z : RationalNormBall Y 2 := ⟨e.val, by
    exact_mod_cast SignedQuotient.norm_signedVector_le_two e⟩
  have hh := iInf_le (fun z : concreteY.Carrier (2 : ℚ≥0) =>
    witnessFormula.realize concreteY (Fin.cons z a)) z
  refine (show (↑(⨅ z : concreteY.Carrier (2 : ℚ≥0),
    witnessFormula.realize concreteY (Fin.cons z a)) : ℝ) ≤
    (witnessFormula.realize concreteY (Fin.cons z a) : ℝ) from hh).trans ?_
  rw [eval_witnessFormula concreteY (Theory.models_completeTheory concreteY)]
  change (encode (max (edgeValue concreteY z)
    |hilbertDifferenceValue concreteY 2 2 (Fin.cons z a) - edgeValue concreteY x'|) : ℝ) ≤ _
  rw [(edgeValue_Y_zero_iff z).mpr ⟨e, rfl⟩, hilbertDifferenceValue_Y 2 2 (by norm_num), edgeValue_Y]
  have hdist :
      |‖z.val.toHilbert - x'.val.toHilbert‖ -
        ConcreteEdgeDistance.edgeDistance x'.val.toHilbert| < ε := by
    simpa [z, dist_eq_norm, norm_sub_rev] using he
  rw [zero_add]
  exact (min_le_right _ _).trans (max_le hε.le (max_le hε.le hdist.le))

theorem exists_edge_approximate (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x : M.Carrier (2 : ℚ≥0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : M.Carrier (2 : ℚ≥0), edgeValue M z < ε ∧
      |hilbertDifferenceValue M 2 2 (Fin.cons z (fun _ => x)) - edgeValue M x| < ε := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let f (z : M.Carrier (2 : ℚ≥0)) :=
    witnessFormula.realize M (Fin.cons z (fun _ => x))
  have hi : (⨅ z, f z) = trueValue := edge_approximate_of_models M hM x
  obtain ⟨z, hz⟩ := exists_lt_iInf_add f δ hδ
  rw [hi, trueValue_coe, zero_add] at hz
  change (witnessFormula.realize M (Fin.cons z (fun _ => x)) : ℝ) < δ at hz
  rw [eval_witnessFormula M hM] at hz
  change min 1 (max 0 (max (edgeValue M z)
    |hilbertDifferenceValue M 2 2 (Fin.cons z (fun _ => x)) - edgeValue M x|)) < δ at hz
  have hmax := (min_lt_iff.mp hz).resolve_left (not_lt_of_ge (min_le_right _ _))
  have hlt := (le_max_right 0 _).trans_lt hmax
  exact ⟨z, (le_max_left _ _).trans_lt (hlt.trans_le (min_le_left _ _)),
    (le_max_right _ _).trans_lt (hlt.trans_le (min_le_left _ _))⟩

end
end YTheoryNIP.IntrinsicFormula
