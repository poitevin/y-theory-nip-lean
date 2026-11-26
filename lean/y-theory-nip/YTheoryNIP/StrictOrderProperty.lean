import YTheoryNIP.SOPGeometry
import YTheoryNIP.NoQuantifierElimination
import ContinuousLogic.Elementary.Universe

/-! Appendix B: the quantifier-free SOP formula and its witnesses. -/

namespace YTheoryNIP.StrictOrderProperty

open NormFormula NormFormula.HalfGraph ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal

noncomputable section

abbrev Context₂ : Context language 2 := fun _ => (2 : ℚ≥0)

private def perturbTerm (t : ℚ) (negative : Bool) : BallTerm Context₂ (2 + t.nnabs * 2) :=
  let ty := smulTerm t (.variable (.ofIndex 1))
  addTerm (.variable (.ofIndex 0)) (if negative then negTerm ty else ty)

private def perturbAtom (t : ℚ) (negative : Bool) : Formula language Context₂ :=
  applyUnary (banachNormFormula _) (perturbTerm t negative)

private def inputs : Fin 4 → Formula language Context₂ :=
  ![perturbAtom 6 false, perturbAtom 6 true, perturbAtom 5 false, perturbAtom 5 true]

private def gate (v : Fin 4 → TruthValue) : ℝ :=
  1 / 2 + (((boundary 14 * (v 0 : ℝ)) ^ 2 + (boundary 14 * (v 1 : ℝ)) ^ 2) -
    ((boundary 12 * (v 2 : ℝ)) ^ 2 + (boundary 12 * (v 3 : ℝ)) ^ 2) - 44) / 1000

/-- The manuscript formula in pure rational Banach-ball syntax. -/
def sopFormula : Formula language Context₂ :=
  composeClamped gate (by unfold gate; fun_prop) inputs

theorem sopFormula_quantifierFree : QuantifierElimination.IsQuantifierFree sopFormula := by
  intro i
  fin_cases i <;> trivial

universe u

def value (M : Prestructure.{0,0,0,u} language)
    (x y : M.Carrier (2 : ℚ≥0)) : TruthValue :=
  sopFormula.realize M (Fin.cons x (fun _ => y))

private theorem eval_perturbAtom (t : ℚ) (negative : Bool)
    (x y : RationalNormBall Y 2) :
    (perturbAtom t negative |>.realize concreteY (Fin.cons x (fun _ => y)) : ℝ) =
      ‖if negative then x.val - (t : ℝ) • y.val else x.val + (t : ℝ) • y.val‖ /
        boundary (2 + t.nnabs * 2) := by
  rw [perturbAtom, eval_applyUnary, eval_banachNormFormula]
  cases negative <;> rfl

private theorem norm_perturb_le (t : ℝ) (ht : 0 ≤ t) (x y : RationalNormBall Y 2) :
    ‖x.val + t • y.val‖ ≤ 2 * (1+t) ∧ ‖x.val - t • y.val‖ ≤ 2 * (1+t) := by
  have hx : ‖x.val‖ ≤ 2 := by simpa using x.property
  have hy : ‖y.val‖ ≤ 2 := by simpa using y.property
  have hty : ‖t • y.val‖ ≤ t * 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hy ht
  exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

private theorem G_bounds (t : ℝ) (ht : 0 ≤ t) (x y : RationalNormBall Y 2) :
    0 ≤ G t x.val y.val ∧ G t x.val y.val ≤ 2 * (2 * (1+t)) ^ 2 := by
  obtain ⟨ha, hb⟩ := norm_perturb_le t ht x y
  have ha₂ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ha
  have hb₂ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  exact ⟨by unfold G; positivity, by unfold G; linarith⟩

/-- The clamp is inactive on the concrete rational balls. -/
theorem eval_sopFormula (x y : RationalNormBall Y 2) :
    (value concreteY x y : ℝ) = 1 / 2 + (G 6 x.val y.val - G 5 x.val y.val - 44) / 1000 := by
  have h5 := G_bounds 5 (by norm_num) x y
  have h6 := G_bounds 6 (by norm_num) x y
  simp only [value, sopFormula, eval_composeClamped, gate, inputs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, eval_perturbAtom]
  have h14 : (2 : ℚ≥0) + (6 : ℚ).nnabs * 2 = 14 := by
    apply NNRat.coe_injective
    norm_num [NNRat.coe_add, NNRat.coe_mul, Rat.coe_nnabs]
  have h12 : (2 : ℚ≥0) + (5 : ℚ).nnabs * 2 = 12 := by
    apply NNRat.coe_injective
    norm_num [NNRat.coe_add, NNRat.coe_mul, Rat.coe_nnabs]
  rw [h14, h12]
  simp only [Bool.false_eq_true, if_false, if_true, Rat.cast_ofNat,
    mul_div_cancel₀ _ (boundary_pos _).ne']
  change (encode (1 / 2 + (G 6 x.val y.val - G 5 x.val y.val - 44) / 1000) : ℝ) = _
  change min 1 (max 0 _) = _
  rw [max_eq_right (by linarith [h5.2, h6.1]), min_eq_right (by linarith [h5.1, h6.2])]

theorem sopFormula_bounds (x y : RationalNormBall Y 2) :
    (168 : ℝ) / 1000 ≤ value concreteY x y ∧
      (value concreteY x y : ℝ) ≤ 848 / 1000 := by
  have h5 := G_bounds 5 (by norm_num) x y
  have h6 := G_bounds 6 (by norm_num) x y
  rw [eval_sopFormula]
  exact ⟨by linarith [h5.2, h6.1], by linarith [h5.1, h6.2]⟩

private theorem norm_col (j : ℕ) (hj : 0 < j) : ‖yInY j‖ = Real.sqrt 2 := by
  change Real.sqrt (‖yVector j‖ ^ 2 + qSeminorm (yVector j) ^ 2) = _
  rw [norm_yVector, q_yVector hj]
  norm_num

private theorem norm_row (i : ℕ) : ‖xInY i‖ = Real.sqrt 2 := by
  have h := QuantifierElimination.norm_rowPoint i
  rw [QuantifierElimination.rowPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    one_div, inv_mul_eq_div] at h
  exact (div_eq_one_iff_eq (Real.sqrt_pos.2 (by norm_num)).ne').mp h

private theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 :=
  (Real.sqrt_le_iff).2 (by norm_num)

def columnBall (j : ℕ) (hj : 0 < j) : RationalNormBall Y 2 :=
  ⟨yInY j, by rw [norm_col j hj]; exact_mod_cast sqrt_two_le_two⟩

def rowBasisBall (i : ℕ) : RationalNormBall Y 2 :=
  ⟨xInY i, by rw [norm_row i]; exact_mod_cast sqrt_two_le_two⟩

theorem eval_column (x : RationalNormBall Y 2) {j : ℕ} (hj : 0 < j) :
    (value concreteY x (columnBall j hj) : ℝ) =
      1 / 2 + (rowMax x.val.toHilbert j hj - rowMin x.val.toHilbert j hj) / 500 := by
  rw [eval_sopFormula]
  change 1 / 2 + (G 6 x.val (yInY j) - G 5 x.val (yInY j) - 44) / 1000 = _
  rw [column_difference x.val (by exact_mod_cast x.property) hj]
  ring

/-- Zero-based versions of the paper's sequences F_(i+3) and E_(i+2). -/
def a (i : ℕ) : RationalNormBall Y 2 := columnBall (i+2) (by omega)

def b (i : ℕ) : RationalNormBall Y 2 := rowBasisBall (i+1)

theorem concrete_monotone (x : RationalNormBall Y 2) (i : ℕ) :
    (value concreteY x (a i) : ℝ) ≤ value concreteY x (a (i+1)) := by
  unfold a
  rw [eval_column, eval_column]
  linarith [rowMax_mono x.val.toHilbert (j := i+2) (k := (i+1)+2) (by omega) (by omega) (by omega),
    rowMin_antitone x.val.toHilbert (j := i+2) (k := (i+1)+2) (by omega) (by omega) (by omega)]

private theorem eval_basis (i j : ℕ) (hj : 1 < j) :
    (value concreteY (rowBasisBall i) (columnBall j (by omega)) : ℝ) =
      1 / 2 + (if i < j then 1 else 0) / 500 := by
  rw [eval_column]
  exact congrArg (fun r : ℝ => 1 / 2 + r / 500) (row_spread_xVector (i := i) hj)

theorem concrete_margin {i j : ℕ} (hij : i < j) :
    (value concreteY (b j) (a i) : ℝ) + 1 / 500 = value concreteY (b (i+1)) (a j) := by
  unfold a b
  rw [eval_basis _ _ (by omega), eval_basis _ _ (by omega), if_neg (by omega), if_pos (by omega)]
  ring

private abbrev Context₃ := Context.cons (2 : ℚ≥0) Context₂

private def placePair (last : Bool) : Term.Substitution Context₂ Context₃
  | _, .ofIndex i => Fin.cases (.variable (.ofIndex 0))
      (fun _ => if last then .variable (.ofIndex 2) else .variable (.ofIndex 1)) i

private def compareBody : Formula language Context₃ :=
  .connective Connective.positiveDifference ![sopFormula.substitute (placePair false),
    sopFormula.substitute (placePair true)]

/-- The universal comparison of the evaluations at the two parameter vectors. -/
def compareFormula : Formula language Context₂ := .iSup (2 : ℚ≥0) compareBody

private theorem eval_compareBody (M : Prestructure.{0,0,0,u} language)
    (x y z : M.Carrier (2 : ℚ≥0)) :
    compareBody.realize M (Fin.cons x (Fin.cons y (fun _ => z))) =
      TruthValue.positiveDifference (value M x y) (value M x z) := by
  let v : M.Assignment Context₃ := Fin.cons x (Fin.cons y (fun _ => z))
  have hy : (fun i => ((placePair false) (.ofIndex i)).realize M v) =
      (Fin.cons x (fun _ => y) : M.Assignment Context₂) := by
    funext i
    fin_cases i <;> rfl
  have hz : (fun i => ((placePair true) (.ofIndex i)).realize M v) =
      (Fin.cons x (fun _ => z) : M.Assignment Context₂) := by
    funext i
    fin_cases i <;> rfl
  change compareBody.realize M v = _
  simp only [compareBody, Formula.realize, Connective.positiveDifference_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Formula.realize_substitute]
  rw [hy,hz]
  rfl

theorem compareFormula_eq_zero_iff (M : Prestructure.{0,0,0,u} language)
    (y z : M.Carrier (2 : ℚ≥0)) :
    compareFormula.realize M (Fin.cons y (fun _ => z)) = trueValue ↔
      ∀ x : M.Carrier (2 : ℚ≥0), value M x y ≤ value M x z := by
  have he (x : M.Carrier (2 : ℚ≥0)) :=
    TruthValue.positiveDifference_eq_trueValue_iff (value M x y) (value M x z)
  change (⨆ x : M.Carrier (2 : ℚ≥0),
    compareBody.realize M (Fin.cons x (Fin.cons y (fun _ => z)))) = trueValue ↔ _
  simp_rw [eval_compareBody]
  constructor
  · intro h x
    apply (he x).mp
    apply le_antisymm _ bot_le
    change _ ≤ trueValue
    rw [← h]
    exact le_iSup (fun w : M.Carrier (2 : ℚ≥0) =>
      TruthValue.positiveDifference (value M w y) (value M w z)) x
  · intro h
    apply le_antisymm _ bot_le
    exact iSup_le (fun x => ((he x).mpr (h x)).le)

private theorem map_pair {M : Prestructure.{0,0,0,u} language}
    (f : ElementaryEmbedding concreteY M) (x y : RationalNormBall Y 2) :
    f.toEmbedding.mapAssignment (Fin.cons x (fun _ => y) : concreteY.Assignment Context₂) =
      (Fin.cons (f (2 : ℚ≥0) x) (fun _ => f (2 : ℚ≥0) y) : M.Assignment Context₂) := by
  funext i
  fin_cases i <;> rfl

private theorem map_value {M : Prestructure.{0,0,0,u} language}
    (f : ElementaryEmbedding concreteY M) (x y : RationalNormBall Y 2) :
    value concreteY x y = value M (f (2 : ℚ≥0) x) (f (2 : ℚ≥0) y) := by
  have h := f.map_formula sopFormula (Fin.cons x (fun _ => y))
  rw [map_pair] at h
  exact h

/-- The pointwise monotonicity holds on the entire target ball, including
vectors outside the image of the elementary embedding. -/
theorem monotone_of_elementary {M : Prestructure.{0,0,0,u} language}
    (f : ElementaryEmbedding concreteY M) (x : M.Carrier (2 : ℚ≥0)) (i : ℕ) :
    (value M x (f (2 : ℚ≥0) (a i)) : ℝ) ≤ value M x (f (2 : ℚ≥0) (a (i+1))) := by
  have h := (compareFormula_eq_zero_iff concreteY (a i) (a (i+1))).mpr
    (fun y => concrete_monotone y i)
  rw [f.map_formula compareFormula, map_pair] at h
  exact (compareFormula_eq_zero_iff M (f (2 : ℚ≥0) (a i)) (f (2 : ℚ≥0) (a (i+1)))).mp h x

/-- The same finite margin is preserved exactly in the target. -/
theorem margin_of_elementary {M : Prestructure.{0,0,0,u} language}
    (f : ElementaryEmbedding concreteY M) {i j : ℕ} (hij : i < j) :
    (value M (f (2 : ℚ≥0) (b j)) (f (2 : ℚ≥0) (a i)) : ℝ) + 1 / 500 =
      value M (f (2 : ℚ≥0) (b (i+1))) (f (2 : ℚ≥0) (a j)) := by
  rw [← map_value f, ← map_value f]
  exact concrete_margin hij

/-- The manuscript's SOP conditions on two sequences in the same closed ball. -/
def SOPWitness (M : Prestructure.{0,0,0,u} language) (φ : Formula language Context₂)
    (ε : ℝ) (p q : ℕ → M.Carrier (2 : ℚ≥0)) : Prop :=
  0 < ε ∧
    (∀ (x : M.Carrier (2 : ℚ≥0)) (i : ℕ),
      φ.realize M (Fin.cons x (fun _ => p i)) ≤
        φ.realize M (Fin.cons x (fun _ => p (i+1)))) ∧
    (∀ i j : ℕ, i < j →
      (φ.realize M (Fin.cons (q j) (fun _ => p i)) : ℝ) + ε ≤
        φ.realize M (Fin.cons (q (i+1)) (fun _ => p j)))

/-- Appendix B with the specified formula, exact margin, and witnesses in
every elementary extension of the concrete rational Banach-ball model. -/
theorem sop_of_elementary {M : Prestructure.{0,0,0,u} language}
    (f : ElementaryEmbedding concreteY M) :
    SOPWitness M sopFormula (1 / 500) (fun i => f (2 : ℚ≥0) (a i)) (fun i => f (2 : ℚ≥0) (b i)) :=
  ⟨by norm_num, monotone_of_elementary f, fun _ _ hij => (margin_of_elementary f hij).le⟩

/-- In each carrier universe a model of Th(Y) has a quantifier-free SOP witness on B₂. -/
theorem theoryY_sop :
    ∃ (φ : Formula language Context₂), QuantifierElimination.IsQuantifierFree φ ∧
      ∃ (M : Prestructure.{0,0,0,u} language), theoryY.Models M ∧
        ∃ p q, SOPWitness M φ (1 / 500) p q := by
  let lift := Prestructure.universeLiftElementaryEmbedding.{0,0,0,0,u} concreteY
  have modelsLift := (lift.models_iff theoryY).mp (Theory.models_completeTheory concreteY)
  exact ⟨sopFormula, sopFormula_quantifierFree, _, modelsLift, _, _, sop_of_elementary lift⟩

end
end YTheoryNIP.StrictOrderProperty
