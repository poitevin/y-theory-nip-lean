import YTheoryNIP.AuxiliaryBallMetric

/-! Closure under the prescribed rational Banach-ball operations in an
arbitrary auxiliary model. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula
open scoped NNReal

noncomputable section

def normValue (M : Prestructure language) (R : ℚ≥0) (x : M.Carrier (some R)) : ℝ :=
  normScale R * ((normFormula R).realize M (fun _ => x) : ℝ)

theorem rawExcess_eq_zero_iff (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier (some R)) : rawExcess M R x = 0 ↔ normValue M R x ≤ (R : ℝ) := by
  unfold rawExcess normValue
  constructor
  · intro h
    linarith [le_max_right 0 (normScale R *
      ((normFormula R).realize M (fun _ => x) : ℝ) - (R : ℝ))]
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

private theorem normValue_concrete (R : ℚ≥0)
    (x : RationalNormBall HalfGraph.HilbertSpace R) :
    normValue concrete.toPrestructure R x = HalfGraph.yNorm x.val := by
  rw [normValue,normFormula_eval,mul_div_cancel₀ _ (normScale_pos _).ne']
  exact congrArg (fun p => augmentedNorm p x.val) q_concrete

/-- For a rational operation, the triangle and homogeneity bound in terms
of the norms of its arguments. -/
def operationBound : {n : ℕ} → {Γ : Fin n → ℚ≥0} → {R : ℚ≥0} →
    RationalBallFunction Γ R → (Fin n → ℝ) → ℝ
  | _, _, _, .inclusion _, v => v 0
  | _, _, _, .zero _, _ => 0
  | _, _, _, .neg _, v => v 0
  | _, _, _, .add _ _, v => v 0 + v 1
  | _, _, _, .smul c _, v => |(c : ℝ)| * v 0

theorem operationBound_continuous {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) : Continuous (operationBound f) := by
  cases f with
  | inclusion _ => exact continuous_apply 0
  | zero _ => exact continuous_const
  | neg _ => exact continuous_apply 0
  | add _ _ => exact (continuous_apply 0).add (continuous_apply 1)
  | smul _ _ => exact continuous_const.mul (continuous_apply 0)

private theorem operationBound_mono {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) : Monotone (operationBound f) := by
  intro v w h
  cases f with
  | inclusion _ => exact h 0
  | zero _ => exact le_rfl
  | neg _ => exact h 0
  | add _ _ => exact add_le_add (h 0) (h 1)
  | smul _ _ => exact mul_le_mul_of_nonneg_left (h 0) (abs_nonneg _)

private theorem operationBound_radius {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) : operationBound f (fun i => (Γ i : ℝ)) ≤ (R : ℝ) := by
  cases f with
  | @inclusion r _ h =>
    change (r : ℝ) ≤ (R : ℝ)
    exact_mod_cast h
  | zero _ => change 0 ≤ (R : ℝ); positivity
  | neg _ => exact le_rfl
  | add r s =>
    change (r : ℝ)+(s : ℝ) ≤ ((r+s : ℚ≥0) : ℝ)
    exact_mod_cast le_rfl
  | smul c r =>
    change |(c : ℝ)| * (r : ℝ) ≤ ((c.nnabs*r : ℚ≥0) : ℝ)
    norm_cast

private theorem concrete_operation_bound {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) (a : concrete.Assignment (HContext Γ)) :
    normValue concrete.toPrestructure R (concrete.functionInterpretation (.hilbert f) a) ≤
      operationBound f (fun i => normValue concrete.toPrestructure (Γ i) (a i)) := by
  simp only [normValue_concrete]
  cases f with
  | inclusion _ => exact le_rfl
  | zero _ =>
    change HalfGraph.ySeminorm 0 ≤ 0
    rw [map_zero]
  | neg _ =>
    let x := (a 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    change HalfGraph.ySeminorm (-x) ≤ HalfGraph.ySeminorm x
    rw [map_neg_eq_map]
  | add _ _ =>
    exact map_add_le_add HalfGraph.ySeminorm
      (a 0 : RationalNormBall HalfGraph.HilbertSpace _).val
      (a 1 : RationalNormBall HalfGraph.HilbertSpace _).val
  | smul c _ =>
    let x := (a 0 : RationalNormBall HalfGraph.HilbertSpace _).val
    change HalfGraph.ySeminorm ((c : ℝ) • x) ≤ |(c : ℝ)| * HalfGraph.ySeminorm x
    rw [map_smul_eq_mul,Real.norm_eq_abs]

private def operationFormulas {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) : Fin (n+1) → Formula language (HContext Γ) :=
  let t : HTerm (HContext Γ) R := .func (.hilbert f) (fun i => .variable (.ofIndex i))
  Fin.cons (liftUnary (normFormula R) t)
    (fun i => liftUnary (normFormula (Γ i)) (.variable (.ofIndex i)))

private def operationExpr {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (f : RationalBallFunction Γ R) (v : Fin (n+1) → TruthValue) : ℝ :=
  normScale R * (v 0 : ℝ) - operationBound f (fun i => normScale (Γ i) * (v i.succ : ℝ))

private theorem operationExpr_eval {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (N : Prestructure language) (f : RationalBallFunction Γ R) (b : N.Assignment (HContext Γ)) :
    operationExpr f (fun i => (operationFormulas f i).realize N b) =
      normValue N R (N.functionInterpretation (.hilbert f) b) -
        operationBound f (fun i => normValue N (Γ i) (b i)) := by
  unfold operationExpr
  simp only [operationFormulas,Fin.cons_zero,Fin.cons_succ,realize_liftUnary,Term.realize]
  rfl

/-- The quantitative bound for each rational operation transfers to any
model of the auxiliary theory. -/
theorem model_operation_bound {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (M : Prestructure language) (hM : Theory.Models theory M)
    (f : RationalBallFunction Γ R) (a : M.Assignment (HContext Γ)) :
    normValue M R (M.functionInterpretation (.hilbert f) a) ≤
      operationBound f (fun i => normValue M (Γ i) (a i)) := by
  have hg : Continuous (operationExpr f) := by
    unfold operationExpr
    apply Continuous.sub (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0)))
    apply (operationBound_continuous f).comp
    exact continuous_pi fun i => continuous_const.mul (continuous_subtype_val.comp (continuous_apply i.succ))
  have h := transfer_formula_le M hM (operationFormulas f) (operationExpr f) hg
    (fun b => by rw [operationExpr_eval]; exact sub_nonpos.mpr (concrete_operation_bound f b)) a
  rw [operationExpr_eval] at h
  exact sub_nonpos.mp h

/-- The auxiliary Hilbert operation restricted to the interpreted balls.
The radius prescribed by the rational Banach signature is respected. -/
def modelBallFunction {n : ℕ} {Γ : Fin n → ℚ≥0} {R : ℚ≥0}
    (M : Prestructure language) (hM : Theory.Models theory M)
    (f : RationalBallFunction Γ R) (a : (i : Fin n) → ModelBall M (Γ i)) :
    ModelBall M R :=
  ⟨M.functionInterpretation (.hilbert f) (fun i => (a i).val), by
    apply (rawExcess_eq_zero_iff M R _).mpr
    apply (model_operation_bound M hM f (fun i => (a i).val)).trans
    exact (operationBound_mono f (fun i => (rawExcess_eq_zero_iff M (Γ i) _).mp
      (a i).property)).trans (operationBound_radius f)⟩

end
end YTheoryNIP.AuxiliaryLanguage
