import YTheoryNIP.RestrictedTransfer

/-! Sign equivalence on the intrinsic zero set. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal

noncomputable section

private abbrev secondContext : Context language 1 := fun _ => (2 : ℚ≥0)

private def secondVariable : BallTerm secondContext (2 : ℚ≥0) := .variable (.ofIndex 0)

/-- Negation interpreted by the pure Banach-ball language. -/
def negPoint (M : Prestructure language) (x : M.Carrier (2 : ℚ≥0)) : M.Carrier (2 : ℚ≥0) :=
  M.functionInterpretation (RationalBallFunction.neg (2 : ℚ≥0)) (fun _ => x)

theorem negPoint_Y (x : RationalNormBall Y 2) :
    (negPoint concreteY x : RationalNormBall Y 2).val = -x.val := rfl

private def negNegFormula : Formula language secondContext :=
  .distance (negTerm (negTerm secondVariable)) secondVariable

private theorem eval_negNegFormula (M : Prestructure language) (x : M.Carrier (2 : ℚ≥0)) :
    negNegFormula.realize M (fun _ => x) =
      normalizedDistance M (2 : ℚ≥0) (negPoint M (negPoint M x)) x := rfl

theorem negPoint_negPoint (M : SecondBallModel) (x : M.pre.Carrier (2 : ℚ≥0)) :
    negPoint M.pre (negPoint M.pre x) = x := by
  have h := transfer_zero M.pre M.modelsY negNegFormula (by
    intro a
    have ha : a = fun _ => a 0 := by
      funext i
      fin_cases i
      rfl
    rw [ha, eval_negNegFormula, show negPoint concreteY (negPoint concreteY (a 0)) =
      a 0 from Subtype.ext (by rw [negPoint_Y, negPoint_Y, neg_neg])]
    apply Subtype.ext
    simp [normalizedDistance_coe]) (fun _ => x)
  rw [eval_negNegFormula] at h
  have hreal : (normalizedDistance M.pre (2 : ℚ≥0)
      (negPoint M.pre (negPoint M.pre x)) x : ℝ) = (trueValue : ℝ) :=
    congrArg ((↑·) : TruthValue → ℝ) h
  rw [normalizedDistance_coe, NNReal.coe_div, trueValue_coe, div_eq_zero_iff] at hreal
  apply M.model.eq_of_nndist_eq_zero
  exact NNReal.coe_eq_zero.mp (hreal.resolve_right (boundary_pos 2).ne')

private def negEdgeTest : Formula language secondContext :=
  composeClamped (fun (v : Fin 2 → TruthValue) => |(v 0 : ℝ) - (v 1 : ℝ)|)
    (by fun_prop) ![applyUnary edgeFormula (negTerm secondVariable), edgeFormula]

private theorem eval_negEdgeTest_eq_zero (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x : M.Carrier (2 : ℚ≥0)) :
    negEdgeTest.realize M (fun _ => x) = trueValue ↔
      edgeValue M (negPoint M x) = edgeValue M x := by
  rw [negEdgeTest, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_applyUnary, abs_nonpos_iff, sub_eq_zero]
  change (edgeFormula.realize M (fun _ => negPoint M x) : ℝ) =
    (edgeFormula.realize M (fun _ => x) : ℝ) ↔ _
  rw [eval_edgeFormula M hM, eval_edgeFormula M hM]
  constructor <;> intro h <;> linarith

theorem edgeValue_negPoint (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x : M.Carrier (2 : ℚ≥0)) :
    edgeValue M (negPoint M x) = edgeValue M x := by
  apply (eval_negEdgeTest_eq_zero M hM x).mp
  apply transfer_zero M hM negEdgeTest _ (fun _ => x)
  intro a
  have ha : a = fun _ => a 0 := by
    funext i
    fin_cases i
    rfl
  rw [ha, eval_negEdgeTest_eq_zero concreteY (Theory.models_completeTheory concreteY),
    edgeValue_Y, edgeValue_Y, negPoint_Y, Y.toHilbert_neg]
  simp [ConcreteEdgeDistance.edgeDistance]

/-- Negation acts on the intrinsic zero set. -/
def negEdge (M : SecondBallModel) (x : Edge M) : Edge M :=
  ⟨negPoint M.pre x.val, (edgeValue_negPoint M.pre M.modelsY x.val).trans x.property⟩

theorem negEdge_negEdge (M : SecondBallModel) (x : Edge M) : negEdge M (negEdge M x) = x :=
  Subtype.ext (negPoint_negPoint M x.val)

/-- Sign equivalence identifies a point with itself and its negative. -/
def intrinsicSignSetoid (M : SecondBallModel) : Setoid (Edge M) where
  r x y := x = y ∨ x = negEdge M y
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, negEdge_negEdge])
    · rintro x y z (h | h) (k | k) <;> rw [h, k] <;> simp [negEdge_negEdge]

def IntrinsicSignClass (M : SecondBallModel) := Quotient (intrinsicSignSetoid M)

end
end YTheoryNIP.IntrinsicFormula
