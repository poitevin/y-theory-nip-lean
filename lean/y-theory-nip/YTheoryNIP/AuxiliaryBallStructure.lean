import YTheoryNIP.AuxiliaryBallOperations

/-! The interpreted rational Banach-ball structure in a complete auxiliary model. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula
open scoped NNReal

noncomputable section

private theorem concrete_operation_dist {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) (a b : concrete.Assignment (HContext Γ)) :
    augmentedDist concrete.toPrestructure R (concrete.functionInterpretation (.hilbert f) a)
      (concrete.functionInterpretation (.hilbert f) b) ≤ operationBound f
      (fun i => augmentedDist concrete.toPrestructure (Γ i) (a i) (b i)) := by
  simp only [augmentedDist_concrete]
  cases f with
  | inclusion _ => exact le_rfl
  | zero _ =>
    change HalfGraph.ySeminorm (0-0) ≤ 0
    rw [sub_self,map_zero]
  | neg _ =>
    let x := (a 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    let y := (b 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    change HalfGraph.ySeminorm (-x - -y) ≤ HalfGraph.ySeminorm (x-y)
    rw [show -x - -y = -(x-y) by abel,map_neg_eq_map]
  | add _ _ =>
    let x := (a 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    let y := (a 1 : RationalNormBall HalfGraph.HilbertSpace _).val
    let x' := (b 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    let y' := (b 1 : RationalNormBall HalfGraph.HilbertSpace _).val
    change HalfGraph.ySeminorm ((x+y)-(x'+y')) ≤
      HalfGraph.ySeminorm (x-x') + HalfGraph.ySeminorm (y-y')
    rw [show (x+y)-(x'+y') = (x-x')+(y-y') by abel]
    exact map_add_le_add HalfGraph.ySeminorm _ _
  | smul c _ =>
    let x := (a 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    let y := (b 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    change HalfGraph.ySeminorm ((c : ℝ) • x - (c : ℝ) • y) ≤
      |(c : ℝ)| * HalfGraph.ySeminorm (x-y)
    rw [← smul_sub,map_smul_eq_mul,Real.norm_eq_abs]

private def distFormulas {k n : ℕ} {Δ : Context language k} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) (x y : (i : Fin n) → HTerm Δ (Γ i)) :
    Fin (n+1) → Formula language Δ :=
  Fin.cons (differenceFormula (.func (.hilbert f) x) (.func (.hilbert f) y))
    (fun i => differenceFormula (x i) (y i))

private def distExpr {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) (v : Fin (n+1) → TruthValue) : ℝ :=
  normScale (R+R) * (v 0 : ℝ) -
    operationBound f (fun i => normScale (Γ i + Γ i) * (v i.succ : ℝ))

private theorem distExpr_eval {k n : ℕ} {Δ : Context language k} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (N : Prestructure language) (f : RationalBallFunction Γ R)
    (x y : (i : Fin n) → HTerm Δ (Γ i)) (a : N.Assignment Δ) :
    distExpr f (fun i => (distFormulas f x y i).realize N a) =
      augmentedDist N R (N.functionInterpretation (.hilbert f) (fun i => (x i).realize N a))
        (N.functionInterpretation (.hilbert f) (fun i => (y i).realize N a)) -
        operationBound f (fun i => augmentedDist N (Γ i) ((x i).realize N a) ((y i).realize N a)) := by
  simp only [distExpr,distFormulas,Fin.cons_zero,Fin.cons_succ,eval_differenceFormula,Term.realize]

private theorem operation_dist_terms {k n : ℕ} {Δ : Context language k}
    {Γ : Fin n → ℚ≥0} {R : ℚ≥0} (M : Prestructure language) (hM : Theory.Models theory M)
    (f : RationalBallFunction Γ R) (x y : (i : Fin n) → HTerm Δ (Γ i)) (a : M.Assignment Δ) :
    augmentedDist M R (M.functionInterpretation (.hilbert f) (fun i => (x i).realize M a))
      (M.functionInterpretation (.hilbert f) (fun i => (y i).realize M a)) ≤
      operationBound f (fun i => augmentedDist M (Γ i) ((x i).realize M a) ((y i).realize M a)) := by
  have hg : Continuous (distExpr f) := by
    unfold distExpr
    apply Continuous.sub (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0)))
    apply (operationBound_continuous f).comp
    exact continuous_pi fun i => continuous_const.mul (continuous_subtype_val.comp (continuous_apply i.succ))
  have h := transfer_formula_le M hM (distFormulas f x y) (distExpr f) hg (fun b => by
    rw [distExpr_eval]
    exact sub_nonpos.mpr (concrete_operation_dist f _ _)) a
  rw [distExpr_eval] at h
  exact sub_nonpos.mp h

private abbrev doubleContext {n : ℕ} (Γ : Fin n → ℚ≥0) : Context language (n+n) :=
  HContext (Fin.append Γ Γ)

private def castPoint (M : Prestructure language) {R S : ℚ≥0} (h : R = S)
    (x : M.Carrier (some R)) : M.Carrier (some S) := h ▸ x

private theorem castPoint_cancel (M : Prestructure language) {R S : ℚ≥0} (h : R = S)
    (x : M.Carrier (some S)) : castPoint M h (castPoint M h.symm x) = x := by
  subst h
  rfl

private def castTerm {n : ℕ} {Γ : Context language n} {R S : ℚ≥0} (h : R = S)
    (t : HTerm Γ R) : HTerm Γ S := h ▸ t

private theorem realize_castTerm {n : ℕ} {Γ : Context language n} {R S : ℚ≥0}
    (M : Prestructure language) (h : R = S) (t : HTerm Γ R) (a : M.Assignment Γ) :
    (castTerm h t).realize M a = castPoint M h (t.realize M a) := by
  subst h
  rfl

private def doubleAssignment {n : ℕ} {Γ : Fin n → ℚ≥0} (M : Prestructure language)
    (a b : M.Assignment (HContext Γ)) : M.Assignment (doubleContext Γ) :=
  Fin.addCases (fun i => castPoint M (Fin.append_left Γ Γ i).symm (a i))
    (fun i => castPoint M (Fin.append_right Γ Γ i).symm (b i))

private def leftVar {n : ℕ} (Γ : Fin n → ℚ≥0) (i : Fin n) :
    HTerm (doubleContext Γ) (Γ i) :=
  castTerm (Fin.append_left Γ Γ i) (.variable (.ofIndex (Fin.castAdd n i)))

private def rightVar {n : ℕ} (Γ : Fin n → ℚ≥0) (i : Fin n) :
    HTerm (doubleContext Γ) (Γ i) :=
  castTerm (Fin.append_right Γ Γ i) (.variable (.ofIndex (Fin.natAdd n i)))

private theorem leftVar_eval {n : ℕ} {Γ : Fin n → ℚ≥0} (M : Prestructure language)
    (a b : M.Assignment (HContext Γ)) (i : Fin n) :
    (leftVar Γ i).realize M (doubleAssignment M a b) = a i := by
  simp only [leftVar,realize_castTerm,Term.realize,doubleAssignment,Fin.addCases_left,
    castPoint_cancel]

private theorem rightVar_eval {n : ℕ} {Γ : Fin n → ℚ≥0} (M : Prestructure language)
    (a b : M.Assignment (HContext Γ)) (i : Fin n) :
    (rightVar Γ i).realize M (doubleAssignment M a b) = b i := by
  simp only [rightVar,realize_castTerm,Term.realize,doubleAssignment,Fin.addCases_right,
    castPoint_cancel]

theorem operation_dist_bound {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (M : Prestructure language) (hM : Theory.Models theory M)
    (f : RationalBallFunction Γ R) (a b : M.Assignment (HContext Γ)) :
    augmentedDist M R (M.functionInterpretation (.hilbert f) a)
      (M.functionInterpretation (.hilbert f) b) ≤ operationBound f
      (fun i => augmentedDist M (Γ i) (a i) (b i)) := by
  have h := operation_dist_terms M hM f (leftVar Γ) (rightVar Γ) (doubleAssignment M a b)
  simpa only [leftVar_eval,rightVar_eval] using h

set_option maxHeartbeats 800000 in
private theorem augmentedDist_le_sum (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) (x y : M.Carrier (some R)) :
    augmentedDist M R x y ≤ normValue M R x + normValue M R y := by
  let neg := M.functionInterpretation (.hilbert (.neg R)) (fun _ => y)
  let a : M.Assignment (HContext (![R,R] : Fin 2 → ℚ≥0)) :=
    Fin.cons x (Fin.cons neg (fun i => i.elim0))
  have h₁ := model_operation_bound M hM (.add R R) a
  have h₂ := model_operation_bound M hM (.neg R) (fun _ => y)
  have h₃ : augmentedDist M R x y =
      normValue M (R+R) (M.functionInterpretation (.hilbert (.add R R)) a) := by
    rw [augmentedDist,augmentedDistFormula,differenceFormula,realize_liftUnary]
    unfold hsub hadd normValue
    apply congrArg (fun z : M.Carrier (some (R+R)) =>
      normScale (R+R) * ((normFormula (R+R)).realize M (fun _ => z) : ℝ))
    rw [Term.realize]
    apply congrArg (M.functionInterpretation (.hilbert (.add R R)))
    funext i
    fin_cases i <;> rfl
  change _ ≤ normValue M R x + normValue M R neg at h₁
  change normValue M R neg ≤ normValue M R y at h₂
  rw [h₃]
  exact h₁.trans (add_le_add_right h₂ _)

private theorem operationBound_modulus {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) (v : Fin n → ℝ) {d : ℝ≥0}
    (h : ∀ i, v i ≤ (d : ℝ)) :
    operationBound f v ≤ (IntrinsicFormula.language.functionModulus f d : ℝ) := by
  cases f with
  | inclusion _ => exact h 0
  | zero _ => exact le_rfl
  | neg _ => exact h 0
  | add _ _ =>
    change v 0 + v 1 ≤ 2 * (d : ℝ)
    linarith [h 0,h 1]
  | smul c _ =>
    change |(c : ℝ)| * v 0 ≤ ((c.nnabs : ℚ≥0) : ℝ) * (d : ℝ)
    have hc : |(c : ℝ)| = ((c.nnabs : ℚ≥0) : ℝ) := by norm_cast
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (h 0) (abs_nonneg _)

/-- The interpreted Banach-ball prestructure uses the actual norm-zero
subballs, the augmented distance, and the original rational operations. -/
def modelBanachPrestructure (M : Prestructure language) (hM : Theory.Models theory M)
    (hC : ∀ R : ℚ≥0, CompleteSpace (M.Carrier (some R))) :
    Prestructure IntrinsicFormula.language where
  Carrier R := ModelBall M R
  carrierNonempty R := @modelBall_nonempty M hM R (hC R)
  carrierPseudoMetric R := modelBallMetric M hM R
  diameter_le := by
    intro R x y
    change ℚ≥0 at R
    rw [← NNReal.coe_le_coe,@coe_nndist _ (modelBallMetric M hM R)]
    change augmentedDist M R x.val y.val ≤ max 1 (2 * (R : ℝ))
    have hx := (rawExcess_eq_zero_iff M R x.val).mp x.property
    have hy := (rawExcess_eq_zero_iff M R y.val).mp y.property
    have hxy := augmentedDist_le_sum M hM R x.val y.val
    exact (show augmentedDist M R x.val y.val ≤ 2 * (R : ℝ) by linarith).trans (le_max_right _ _)
  functionInterpretation := modelBallFunction M hM
  predicateInterpretation := nofun
  function_control := by
    intro n Γ R f a b
    rw [← NNReal.coe_le_coe,@coe_nndist _ (modelBallMetric M hM R)]
    let T := @tupleNNDist IntrinsicFormula.language (ModelBall M)
      (modelBallMetric M hM) n Γ a b
    change augmentedDist M R
      (M.functionInterpretation (.hilbert f) (fun i => (a i).val))
      (M.functionInterpretation (.hilbert f) (fun i => (b i).val)) ≤
      (IntrinsicFormula.language.functionModulus f T : ℝ)
    apply (operation_dist_bound M hM f _ _).trans
    apply operationBound_modulus f
    intro i
    have h := @nndist_le_tupleNNDist IntrinsicFormula.language (ModelBall M)
      (modelBallMetric M hM) n Γ a b i
    have hr := (NNReal.coe_le_coe.mpr h :
      (@nndist _ (modelBallMetric M hM (Γ i)).toNNDist (a i) (b i) : ℝ) ≤ (T : ℝ))
    rwa [@coe_nndist _ (modelBallMetric M hM (Γ i))] at hr
  predicate_control := nofun

/-- Separated auxiliary models yield separated Banach-ball structures. -/
def modelBanachStructure (M : Structure language) (hM : Theory.Models theory M.toPrestructure)
    (hC : ∀ R : ℚ≥0, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    Structure IntrinsicFormula.language where
  toPrestructure := modelBanachPrestructure M.toPrestructure hM hC
  eq_of_nndist_eq_zero := by
    intro R x y h
    apply Subtype.ext
    have h₁ := (augmentedDist_comparison M.toPrestructure hM R x.val y.val).1
    have h₂ : augmentedDist M.toPrestructure R x.val y.val = 0 := by
      exact congrArg NNReal.toReal h
    rw [h₂] at h₁
    apply M.eq_of_nndist_eq_zero
    rw [← NNReal.coe_eq_zero,coe_nndist]
    exact le_antisymm h₁ dist_nonneg

end
end YTheoryNIP.AuxiliaryLanguage
