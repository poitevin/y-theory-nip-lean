import YTheoryNIP.IntrinsicSign

/-! Descending the intrinsic predicates to sign classes. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal RealInnerProductSpace

noncomputable section

universe u

private def substitutePair {n : ℕ} {Γ : Context language n}
    (x y : BallTerm Γ (2 : ℚ≥0)) : Term.Substitution (pairContext 2 2) Γ
  | _, .ofIndex i => Fin.cases x (fun j => Fin.cases y (fun k => k.elim0) j) i

def applyPair {n : ℕ} {Γ : Context language n}
    (φ : Formula language (pairContext 2 2)) (x y : BallTerm Γ (2 : ℚ≥0)) : Formula language Γ :=
  φ.substitute (substitutePair x y)

/-- Evaluate a binary representative-level formula on two points of the second ball. -/
def atomValue (φ : Formula language (pairContext 2 2)) (M : Prestructure language)
    (x y : M.Carrier (2 : ℚ≥0)) : TruthValue :=
  φ.realize M (Fin.cons x (fun _ => y))

theorem eval_applyPair {n : ℕ} {Γ : Context language n}
    (φ : Formula language (pairContext 2 2)) (x y : BallTerm Γ (2 : ℚ≥0))
    (M : Prestructure language) (a : M.Assignment Γ) :
    (applyPair φ x y).realize M a = atomValue φ M (x.realize M a) (y.realize M a) := by
  rw [applyPair, Formula.realize_substitute, atomValue]
  congr 1
  funext i
  fin_cases i <;> rfl

private def signTest (φ : Formula language (pairContext 2 2)) :
    Formula language (pairContext 2 2) :=
  let x : BallTerm (pairContext 2 2) (2 : ℚ≥0) := .variable (.ofIndex 0)
  let y : BallTerm (pairContext 2 2) (2 : ℚ≥0) := .variable (.ofIndex 1)
  composeClamped (fun (v : Fin 3 → TruthValue) =>
    max |(v 0 : ℝ) - (v 1 : ℝ)| |(v 0 : ℝ) - (v 2 : ℝ)|) (by fun_prop)
    ![φ, applyPair φ y x, applyPair φ x (negTerm y)]

private theorem signTest_eq_zero (φ : Formula language (pairContext 2 2))
    (M : Prestructure language) (x y : M.Carrier (2 : ℚ≥0)) :
    atomValue (signTest φ) M x y = trueValue ↔
      atomValue φ M x y = atomValue φ M y x ∧
      atomValue φ M x y = atomValue φ M x (negPoint M y) := by
  rw [atomValue, signTest, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eval_applyPair, max_le_iff, abs_nonpos_iff, sub_eq_zero]
  change
    ((atomValue φ M x y : ℝ) = (atomValue φ M y x : ℝ) ∧
      (atomValue φ M x y : ℝ) = (atomValue φ M x (negPoint M y) : ℝ)) ↔ _
  simp only [Subtype.coe_inj]

/-- Symmetry and invariance under negating the second argument transfer simultaneously. -/
theorem signLaws_of_models (φ : Formula language (pairContext 2 2))
    (h : ∀ x y : RationalNormBall Y 2,
      atomValue φ concreteY x y = atomValue φ concreteY y x ∧
      atomValue φ concreteY x y = atomValue φ concreteY x (negPoint concreteY y))
    (M : Prestructure language) (hM : Theory.Models theoryY M) (x y : M.Carrier (2 : ℚ≥0)) :
    atomValue φ M x y = atomValue φ M y x ∧
    atomValue φ M x y = atomValue φ M x (negPoint M y) := by
  apply (signTest_eq_zero φ M x y).mp
  apply transfer_zero M hM (signTest φ) _ (Fin.cons x (fun _ => y))
  intro a
  have ha : a = Fin.cons (a 0) (fun _ => a 1) := by
    funext i
    fin_cases i <;> rfl
  rw [ha]
  exact (signTest_eq_zero φ concreteY (a 0) (a 1)).mpr (h (a 0) (a 1))

theorem delta_signLaws (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x y : M.Carrier (2 : ℚ≥0)) :
    atomValue deltaFormula M x y = atomValue deltaFormula M y x ∧
    atomValue deltaFormula M x y = atomValue deltaFormula M x (negPoint M y) := by
  apply signLaws_of_models deltaFormula _ M hM
  intro a b
  constructor
  · apply Subtype.ext
    change (deltaFormula.realize concreteY _ : ℝ) = (deltaFormula.realize concreteY _ : ℝ)
    rw [eval_deltaFormula_concrete, eval_deltaFormula_concrete]
    change min 1 (min ‖a.val.toHilbert - b.val.toHilbert‖ ‖a.val.toHilbert + b.val.toHilbert‖) =
      min 1 (min ‖b.val.toHilbert - a.val.toHilbert‖ ‖b.val.toHilbert + a.val.toHilbert‖)
    rw [norm_sub_rev, add_comm]
  · apply Subtype.ext
    change (deltaFormula.realize concreteY _ : ℝ) = (deltaFormula.realize concreteY _ : ℝ)
    rw [eval_deltaFormula_concrete, eval_deltaFormula_concrete]
    change min 1 (min ‖a.val.toHilbert - b.val.toHilbert‖ ‖a.val.toHilbert + b.val.toHilbert‖) =
      min 1 (min ‖a.val.toHilbert - (negPoint concreteY b).val.toHilbert‖
        ‖a.val.toHilbert + (negPoint concreteY b).val.toHilbert‖)
    rw [negPoint_Y, Y.toHilbert_neg, sub_neg_eq_add, ← sub_eq_add_neg, min_comm ‖a.val.toHilbert - b.val.toHilbert‖]

theorem mu_signLaws (M : Prestructure language) (hM : Theory.Models theoryY M)
    (x y : M.Carrier (2 : ℚ≥0)) :
    atomValue muFormula M x y = atomValue muFormula M y x ∧
    atomValue muFormula M x y = atomValue muFormula M x (negPoint M y) := by
  apply signLaws_of_models muFormula _ M hM
  intro a b
  constructor
  · apply Subtype.ext
    change (muFormula.realize concreteY _ : ℝ) = (muFormula.realize concreteY _ : ℝ)
    rw [eval_muFormula_concrete, eval_muFormula_concrete]
    change min 1 (2 * |⟪a.val.toHilbert, b.val.toHilbert⟫|) =
      min 1 (2 * |⟪b.val.toHilbert, a.val.toHilbert⟫|)
    rw [real_inner_comm]
  · apply Subtype.ext
    change (muFormula.realize concreteY _ : ℝ) = (muFormula.realize concreteY _ : ℝ)
    rw [eval_muFormula_concrete, eval_muFormula_concrete]
    change min 1 (2 * |⟪a.val.toHilbert, b.val.toHilbert⟫|) =
      min 1 (2 * |⟪a.val.toHilbert, (negPoint concreteY b).val.toHilbert⟫|)
    rw [negPoint_Y, Y.toHilbert_neg, inner_neg_right, abs_neg]

private def descendAtom (M : SecondBallModel)
    (φ : Formula language (pairContext 2 2))
    (h : ∀ x y : M.pre.Carrier (2 : ℚ≥0),
      atomValue φ M.pre x y = atomValue φ M.pre y x ∧
      atomValue φ M.pre x y = atomValue φ M.pre x (negPoint M.pre y)) :
    IntrinsicSignClass M → IntrinsicSignClass M → TruthValue :=
  Quotient.lift₂ (fun x y : Edge M => atomValue φ M.pre x.val y.val) (by
    intro x y p q hx hy
    have hr (z : Edge M) : atomValue φ M.pre z.val y.val = atomValue φ M.pre z.val q.val := by
      rcases hy with hy | hy
      · rw [hy]
      · rw [hy]
        exact (h z.val q.val).2.symm
    change atomValue φ M.pre x.val y.val = atomValue φ M.pre p.val q.val
    rw [hr x]
    rcases hx with hx | hx
    · rw [hx]
    · rw [hx, (h (negEdge M p).val q.val).1]
      exact (h q.val p.val).2.symm.trans (h q.val p.val).1)

/-- The intrinsic truncated distance on the sign quotient. -/
def intrinsicDelta (M : SecondBallModel) :
    IntrinsicSignClass M → IntrinsicSignClass M → TruthValue :=
  descendAtom M deltaFormula (delta_signLaws M.pre M.modelsY)

/-- The intrinsic incidence predicate on the sign quotient. -/
def intrinsicMu (M : SecondBallModel) :
    IntrinsicSignClass M → IntrinsicSignClass M → TruthValue :=
  descendAtom M muFormula (mu_signLaws M.pre M.modelsY)

private theorem plusSquare_eq_minusNeg (M : SecondBallModel)
    (x y : M.pre.Carrier (2 : ℚ≥0)) :
    (plusSquareFormula 2 2).realize M.pre (Fin.cons x (fun _ => y)) =
      (minusSquareFormula 2 2).realize M.pre (Fin.cons x (fun _ => negPoint M.pre y)) := by
  have h : (plusTerm 2 2).realize M.pre (Fin.cons x (fun _ => y)) =
      (minusTerm 2 2).realize M.pre (Fin.cons x (fun _ => negPoint M.pre y)) := by
    simp only [plusTerm, minusTerm, addTerm, negTerm, Term.realize]
    apply congrArg (M.pre.functionInterpretation (RationalBallFunction.add 2 2))
    funext i
    fin_cases i
    · rfl
    · change y = negPoint M.pre (negPoint M.pre y)
      exact (negPoint_negPoint M y).symm
  rw [plusSquareFormula, minusSquareFormula, eval_applyUnary, eval_applyUnary, h]

theorem delta_as_metric_min (M : SecondBallModel) (x y : M.pre.Carrier (2 : ℚ≥0)) :
    (atomValue deltaFormula M.pre x y : ℝ) =
      min 1 (min (hDist M.pre x y) (hDist M.pre x (negPoint M.pre y))) := by
  rw [atomValue, eval_deltaFormula, plusSquare_eq_minusNeg]
  rfl

private theorem hDist_eq_zero (M : SecondBallModel) (x y : M.pre.Carrier (2 : ℚ≥0)) :
    hDist M.pre x y = 0 ↔ x = y := by
  letI : MetricSpace (HilbertBall M.model) := hilbertBallMetric M.model M.modelsY
  exact @dist_eq_zero _ _ (show HilbertBall M.model from x) (show HilbertBall M.model from y)

/-- Vanishing of the intrinsic quotient distance is equality of sign classes. -/
theorem intrinsicDelta_eq_zero (M : SecondBallModel) (p q : IntrinsicSignClass M) :
    (intrinsicDelta M p q : ℝ) = 0 ↔ p = q := by
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      change (atomValue deltaFormula M.pre x.val y.val : ℝ) = 0 ↔ _
      rw [delta_as_metric_min]
      constructor
      · intro h
        rcases min_le_iff.mp h.le with h₁ | h₂
        · norm_num at h₁
        · rcases min_le_iff.mp h₂ with hx | hy
          · have h' := (hDist_eq_zero M _ _).mp
              (le_antisymm hx (show 0 ≤ hDist M.pre x.val y.val from Real.sqrt_nonneg _))
            exact Quotient.sound (Or.inl (Subtype.ext h'))
          · have h' := (hDist_eq_zero M _ _).mp
              (le_antisymm hy (show 0 ≤ hDist M.pre x.val (negPoint M.pre y.val)
                from Real.sqrt_nonneg _))
            exact Quotient.sound (Or.inr (Subtype.ext h'))
      · intro h
        have he : x = y ∨ x = negEdge M y := Quotient.exact h
        rcases he with he | he
        · have h' := (hDist_eq_zero M x.val y.val).mpr (congrArg Subtype.val he)
          rw [h', min_eq_left (show 0 ≤ hDist M.pre x.val (negPoint M.pre y.val) from
            Real.sqrt_nonneg _), min_eq_right zero_le_one]
        · have h' := (hDist_eq_zero M x.val (negPoint M.pre y.val)).mpr (congrArg Subtype.val he)
          rw [h', min_eq_right (show 0 ≤ hDist M.pre x.val y.val from Real.sqrt_nonneg _),
            min_eq_right zero_le_one]

theorem intrinsicDelta_discrete (M : SecondBallModel.{u}) (p q : IntrinsicSignClass M) :
    (intrinsicDelta M p q : ℝ) = 0 ∨ (intrinsicDelta M p q : ℝ) = 1 := by
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y => exact deltaFormula_discrete_on_edges M x y

theorem intrinsicDelta_eq_one_iff (M : SecondBallModel.{u}) (p q : IntrinsicSignClass M) :
    (intrinsicDelta M p q : ℝ) = 1 ↔ p ≠ q := by
  constructor
  · intro h he
    have hzero := (intrinsicDelta_eq_zero M p q).mpr he
    linarith
  · intro h
    exact (intrinsicDelta_discrete M p q).resolve_left (fun hzero =>
      h ((intrinsicDelta_eq_zero M p q).mp hzero))

theorem intrinsicMu_discrete (M : SecondBallModel.{u}) (p q : IntrinsicSignClass M) :
    (intrinsicMu M p q : ℝ) = 0 ∨ (intrinsicMu M p q : ℝ) = 1 := by
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y => exact muFormula_discrete_on_edges M x y

private def diagonalMuTest : Formula language (pairContext 2 2) :=
  let x : BallTerm (pairContext 2 2) (2 : ℚ≥0) := .variable (.ofIndex 0)
  complement (applyPair muFormula x x)

private theorem eval_diagonalMuTest (M : SecondBallModel.{u}) (x y : Edge M) :
    (diagonalMuTest.realize M.pre (Fin.cons x.val (fun _ => y.val)) : ℝ) =
      1 - (atomValue muFormula M.pre x.val x.val : ℝ) := by
  rw [diagonalMuTest, eval_complement, eval_applyPair]
  rfl

/-- The incidence relation is reflexive on intrinsic sign classes. -/
theorem intrinsicMu_self (M : SecondBallModel.{u}) (p : IntrinsicSignClass M) :
    (intrinsicMu M p p : ℝ) = 1 := by
  induction p using Quotient.inductionOn with
  | _ x =>
    change (atomValue muFormula M.pre x.val x.val : ℝ) = 1
    have hc (a b : Edge concreteModel) :
        diagonalMuTest.realize concreteY (Fin.cons a.val (fun _ => b.val)) = trueValue := by
      apply Subtype.ext
      change (diagonalMuTest.realize concreteModel.pre (Fin.cons a.val (fun _ => b.val)) : ℝ) = 0
      rw [eval_diagonalMuTest]
      obtain ⟨e, he⟩ := (edgeValue_Y_zero_iff a.val).mp a.property
      have ha : (a.val : RationalNormBall Y 2) = ⟨e.val, by
        exact_mod_cast SignedQuotient.norm_signedVector_le_two e⟩ := Subtype.ext he.symm
      have hm : (atomValue muFormula concreteModel.pre a.val a.val : ℝ) =
          SignedQuotient.mu (Quotient.mk SignedQuotient.signSetoid e)
            (Quotient.mk SignedQuotient.signSetoid e) := by
        change (muFormula.realize concreteY (Fin.cons (a.val : RationalNormBall Y 2)
          (fun _ => a.val)) : ℝ) = _
        rw [ha]
        exact eval_muFormula_Y e e
      rw [hm, SignedQuotient.mu_self, sub_self]
    have h := transfer_edge_pair diagonalMuTest hc M x x
    have h' := congrArg ((↑·) : TruthValue → ℝ) h
    change (diagonalMuTest.realize M.pre (Fin.cons x.val (fun _ => x.val)) : ℝ) = 0 at h'
    rw [eval_diagonalMuTest] at h'
    linarith

/-- The single binary relation of Lemma 3.3 on the intrinsic quotient. -/
instance intrinsicCellStructure (M : SecondBallModel.{u}) :
    CellGraph.language.Structure (IntrinsicSignClass M) where
  funMap f := nomatch f
  RelMap
    | .parallel, a => (intrinsicMu M (a 0) (a 1) : ℝ) = 1

end
end YTheoryNIP.IntrinsicFormula
