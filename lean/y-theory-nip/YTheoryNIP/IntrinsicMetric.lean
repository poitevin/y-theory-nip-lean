import YTheoryNIP.IntrinsicEdges
import YTheoryNIP.EdgeDistance

/-! The transferred metric on the second ball, kept separate from its Banach metric. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal

noncomputable section

/-- The intrinsic distance between two points of the second ball. -/
def hDist (M : Prestructure language) (x y : M.Carrier (2 : ℚ≥0)) : ℝ :=
  hilbertDifferenceValue M 2 2 (Fin.cons x (fun _ => y))

private def differenceSquare {n : ℕ} {Γ : Context language n}
    (x y : BallTerm Γ (2 : ℚ≥0)) : Formula language Γ :=
  applyUnary (hilbertSquareFormula (2 + 2)) (addTerm x (negTerm y))

private theorem eval_differenceSquare {n : ℕ} {Γ : Context language n}
    (x y : BallTerm Γ (2 : ℚ≥0)) (M : Prestructure language) (a : M.Assignment Γ) :
    Real.sqrt ((differenceSquare x y).realize M a / squareScale (2 + 2)) =
      hDist M (x.realize M a) (y.realize M a) := by
  have h : (addTerm x (negTerm y)).realize M a =
      (minusTerm 2 2).realize M (Fin.cons (x.realize M a) (fun _ => y.realize M a)) := by
    simp only [addTerm, negTerm, minusTerm, Term.realize]
    apply congrArg (M.functionInterpretation (RationalBallFunction.add 2 2))
    funext i
    fin_cases i <;> rfl
  rw [differenceSquare, eval_applyUnary, hDist, hilbertDifferenceValue,
    minusSquareFormula, eval_applyUnary, h]

private abbrev tripleContext : Context language 3 := fun _ => (2 : ℚ≥0)

private def tripleVariable (i : Fin 3) : BallTerm tripleContext (2 : ℚ≥0) :=
  .variable (.ofIndex i)

private def metricExpression (v : Fin 6 → TruthValue) : ℝ :=
  let a i := Real.sqrt ((v i : ℝ) / squareScale (2 + 2))
  let d := boundary 2 * (v 5 : ℝ)
  max (a 0) (max |a 1 - a 2| (max (a 3 - (a 1 + a 4))
    (max (a 1 - d) (d - Real.sqrt 3 * a 1))))

private def metricFormula : Formula language tripleContext :=
  let x := tripleVariable 0
  let y := tripleVariable 1
  let z := tripleVariable 2
  composeClamped metricExpression (by unfold metricExpression; fun_prop)
    ![differenceSquare x x, differenceSquare x y, differenceSquare y x,
      differenceSquare x z, differenceSquare y z, Formula.distance x y]

private theorem metricFormula_eq_zero (M : Prestructure language)
    (a : M.Assignment tripleContext) :
    metricFormula.realize M a = trueValue ↔
      hDist M (a 0) (a 0) ≤ 0 ∧
      hDist M (a 0) (a 1) = hDist M (a 1) (a 0) ∧
      hDist M (a 0) (a 2) ≤ hDist M (a 0) (a 1) + hDist M (a 1) (a 2) ∧
      hDist M (a 0) (a 1) ≤ dist (a 0) (a 1) ∧
      dist (a 0) (a 1) ≤ Real.sqrt 3 * hDist M (a 0) (a 1) := by
  rw [metricFormula, eval_composeClamped, encode_eq_trueValue_iff]
  have h5 : (5 : Fin 6) = (4 : Fin 5).succ := rfl
  simp only [metricExpression, h5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, eval_differenceSquare, tripleVariable, Term.realize,
    Formula.realize, normalizedDistance_coe, NNReal.coe_div, coe_nndist,
    max_le_iff, sub_nonpos, abs_nonpos_iff, sub_eq_zero]
  have h (x y : M.Carrier (2 : ℚ≥0)) :
      boundary 2 * (dist x y / ((language.metricBound (2 : ℚ≥0)) : ℝ)) =
        dist x y := mul_div_cancel₀ _ (boundary_pos 2).ne'
  rw [h]

theorem hDist_Y (x y : RationalNormBall Y 2) :
    hDist concreteY x y = ‖x.val.toHilbert - y.val.toHilbert‖ :=
  hilbertDifferenceValue_Y 2 2 (by norm_num) (Fin.cons x (fun _ => y))

/-- Metric and comparison laws for the intrinsic distance on `B₂`. -/
theorem hDist_laws (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x y z : M.Carrier (2 : ℚ≥0)) :
    hDist M x x = 0 ∧
    hDist M x y = hDist M y x ∧
    hDist M x z ≤ hDist M x y + hDist M y z ∧
    hDist M x y ≤ dist x y ∧
    dist x y ≤ Real.sqrt 3 * hDist M x y := by
  let a : M.Assignment tripleContext := ![x, y, z]
  have h := (metricFormula_eq_zero M a).mp (transfer_zero M hM metricFormula (by
    intro b
    apply (metricFormula_eq_zero concreteY b).mpr
    simp only [hDist_Y, sub_self, norm_zero, le_refl, true_and]
    refine ⟨norm_sub_rev _ _, norm_sub_le_norm_sub_add_norm_sub _ _ _, ?_, ?_⟩
    · change ‖(b 0).val.toHilbert - (b 1).val.toHilbert‖ ≤ dist (b 0).val (b 1).val
      rw [dist_eq_norm]
      simpa [sub_eq_add_neg] using Y.hilbert_norm_le_norm ((b 0).val - (b 1).val)
    · change dist (b 0).val (b 1).val ≤ _
      rw [dist_eq_norm]
      simpa [sub_eq_add_neg] using Y.norm_le_sqrtThree_mul_hilbert_norm
        ((b 0).val - (b 1).val)) a)
  change hDist M x x ≤ 0 ∧ _ at h
  exact ⟨le_antisymm h.1 (Real.sqrt_nonneg _), h.2⟩

/-- The second ball equipped with the intrinsic distance. The type has a separate
name so that the two metric instances do not compete. -/
def HilbertBall (M : Structure language) := M.Carrier (2 : ℚ≥0)

@[implicit_reducible]
def hilbertBallMetric (M : Structure language)
    (hM : Theory.Models theoryY M.toPrestructure) : MetricSpace (HilbertBall M) where
  dist := hDist M.toPrestructure
  dist_self x := (hDist_laws M.toPrestructure hM x x x).1
  dist_comm x y := (hDist_laws M.toPrestructure hM x y y).2.1
  dist_triangle x y z := (hDist_laws M.toPrestructure hM x y z).2.2.1
  eq_of_dist_eq_zero := by
    intro x y h
    have hc := (hDist_laws M.toPrestructure hM x y y).2.2.2.2
    change hDist M.toPrestructure x y = 0 at h
    rw [h, mul_zero] at hc
    apply M.eq_of_nndist_eq_zero
    rw [← NNReal.coe_eq_zero, coe_nndist]
    exact le_antisymm hc dist_nonneg

/-- Completeness in the intrinsic metric follows from completeness of the
original ball and the two metric comparisons. -/
theorem hilbertBall_complete (M : Structure language)
    (hM : Theory.Models theoryY M.toPrestructure)
    (hcomplete : @CompleteSpace (M.Carrier (2 : ℚ≥0))
      (M.carrierPseudoMetric (2 : ℚ≥0)).toUniformSpace) :
    @CompleteSpace (HilbertBall M) (hilbertBallMetric M hM).toUniformSpace := by
  letI : MetricSpace (HilbertBall M) := hilbertBallMetric M hM
  letI : PseudoMetricSpace (M.Carrier (2 : ℚ≥0)) := M.carrierPseudoMetric (2 : ℚ≥0)
  letI : CompleteSpace (M.Carrier (2 : ℚ≥0)) := hcomplete
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hu
  let v (n : ℕ) : M.Carrier (2 : ℚ≥0) := u n
  have hv : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    obtain ⟨N, hN⟩ := hu (ε / Real.sqrt 3) (div_pos hε hs)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hb := (hDist_laws M.toPrestructure hM (v n) (v m) (v m)).2.2.2.2
    have ht : hDist M.toPrestructure (v n) (v m) < ε / Real.sqrt 3 := hN n hn m hm
    exact hb.trans_lt (by linarith [(lt_div_iff₀ hs).mp ht])
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨(show HilbertBall M from y), ?_⟩
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hy ε hε
  refine ⟨N, fun n hn => ?_⟩
  exact ((hDist_laws M.toPrestructure hM (v n) y y).2.2.2.1).trans_lt (hN n hn)

/-- Every error tolerance has an actual zero within that error of the
intrinsic distance. -/
theorem exists_near_edge (M : Structure language)
    (hM : Theory.Models theoryY M.toPrestructure)
    (hcomplete : @CompleteSpace (M.Carrier (2 : ℚ≥0))
      (M.carrierPseudoMetric (2 : ℚ≥0)).toUniformSpace)
    (x : M.Carrier (2 : ℚ≥0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : M.Carrier (2 : ℚ≥0), edgeValue M.toPrestructure z = 0 ∧
      hDist M.toPrestructure x z < edgeValue M.toPrestructure x + ε := by
  letI : MetricSpace (HilbertBall M) := hilbertBallMetric M hM
  letI : CompleteSpace (HilbertBall M) := hilbertBall_complete M hM hcomplete
  exact EdgeDistance.exists_near_zero (A := HilbertBall M) (edgeValue M.toPrestructure)
    (fun _ => Real.sqrt_nonneg _)
    (fun a b => edge_lipschitz_of_models M.toPrestructure hM (Fin.cons a (fun _ => b)))
    (fun a ε hε => by
      obtain ⟨b, hb, hb'⟩ := exists_edge_approximate M.toPrestructure hM a hε
      have hsym := (hDist_laws M.toPrestructure hM a b b).2.1
      exact ⟨b, hb, by change |hDist M.toPrestructure a b - _| < _; rwa [hsym]⟩)
    x hε

/-- Equation (13) is the distance to the intrinsic zero set in a complete model.
The supplied completeness is for the original Banach metric on `B₂`. -/
theorem edge_infDist_of_models (M : Structure language)
    (hM : Theory.Models theoryY M.toPrestructure)
    (hcomplete : @CompleteSpace (M.Carrier (2 : ℚ≥0))
      (M.carrierPseudoMetric (2 : ℚ≥0)).toUniformSpace)
    (x : HilbertBall M) :
    @Metric.infDist (HilbertBall M) (hilbertBallMetric M hM).toPseudoMetricSpace
      x {z | edgeValue M.toPrestructure z = 0} = edgeValue M.toPrestructure x := by
  letI : MetricSpace (HilbertBall M) := hilbertBallMetric M hM
  letI : CompleteSpace (HilbertBall M) := hilbertBall_complete M hM hcomplete
  apply EdgeDistance.infDist_zeroSet
  · exact fun _ => Real.sqrt_nonneg _
  · intro a b
    exact edge_lipschitz_of_models M.toPrestructure hM (Fin.cons a (fun _ => b))
  · intro a ε hε
    obtain ⟨b, hb, hb'⟩ := exists_edge_approximate M.toPrestructure hM a hε
    have hsym := (hDist_laws M.toPrestructure hM a b b).2.1
    exact ⟨b, hb, by change |hDist M.toPrestructure a b - _| < _; rwa [hsym]⟩

end
end YTheoryNIP.IntrinsicFormula
