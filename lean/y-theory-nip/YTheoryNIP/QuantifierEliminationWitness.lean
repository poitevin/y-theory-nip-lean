import YTheoryNIP.SignedFirstRow
import YTheoryNIP.ConcreteEdgeDistance

/-! The two concrete vectors and the separating first-row predicate. -/

namespace YTheoryNIP.QuantifierElimination

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open NormFormula.HalfGraph SignedQuotient
open scoped NNReal RealInnerProductSpace Classical

noncomputable section

private theorem norm_xVector (i : ℕ) : ‖xVector i‖ = 1 := by
  have h : ‖xVector i‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, xVector_fst, xVector_snd, basisVector_norm, norm_zero]
    norm_num
  nlinarith [norm_nonneg (xVector i)]

private theorem q_xVector (i : ℕ) : qSeminorm (xVector i) = 1 := by
  have h (p : OrderedPair) : |(xVector i).fst p.val.1 + (xVector i).snd p.val.2| =
      if p.val.1 = i then 1 else 0 := by
    rw [xVector_fst, xVector_snd, basisVector_apply]
    rw [show (0 : RealL2) p.val.2 = 0 from rfl, add_zero]
    by_cases hi : p.val.1 = i
    · simp [hi]
    · simp [hi, Ne.symm hi]
  apply le_antisymm
  · rw [qSeminorm_apply]
    apply ciSup_le
    intro p
    rw [h]
    split_ifs <;> norm_num
  · let p : OrderedPair := ⟨(i,i+1),Nat.lt_succ_self i⟩
    have hp := pairSeminorm_le_qSeminorm p (xVector i)
    change |(xVector i).fst p.val.1 + (xVector i).snd p.val.2| ≤ _ at hp
    rw [h, if_pos rfl] at hp
    exact hp

def rowPoint (i : ℕ) : Y := (1 / Real.sqrt 2 : ℝ) • xInY i

theorem norm_rowPoint (i : ℕ) : ‖rowPoint i‖ = 1 := by
  have hx : ‖xInY i‖ = Real.sqrt 2 := by
    change Real.sqrt (‖xVector i‖ ^ 2 + qSeminorm (xVector i) ^ 2) = _
    congr 1
    rw [norm_xVector, q_xVector]
    norm_num
  rw [rowPoint, norm_smul, hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

theorem hilbert_norm_rowPoint (i : ℕ) : ‖(rowPoint i).toHilbert‖ = 1 / Real.sqrt 2 := by
  rw [rowPoint, Y.toHilbert_smul, xInY_toHilbert, norm_smul, norm_xVector,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem q_rowPoint (i : ℕ) : qSeminorm (rowPoint i).toHilbert = 1 / Real.sqrt 2 := by
  rw [rowPoint, Y.toHilbert_smul, xInY_toHilbert, map_smul_eq_mul, q_xVector,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

abbrev UnitContext : Context language 1 := fun _ => (1 : ℚ≥0)

def rowBall (i : ℕ) : RationalNormBall Y 1 :=
  ⟨rowPoint i, by rw [norm_rowPoint]; norm_num⟩

def rowInput (i : ℕ) : concreteY.Assignment UnitContext := fun _ => rowBall i

private abbrev bodyContext : Context language 2 := Context.cons (2 : ℚ≥0) UnitContext

private def swapPair : Term.Substitution (pairContext 1 2) bodyContext
  | _, .ofIndex i => Fin.cases (.variable (.ofIndex 1))
      (fun j => Fin.cases (.variable (.ofIndex 0)) (fun k => k.elim0) j) i

private def absInner : Formula language (pairContext 1 2) :=
  composeClamped (fun (v : Fin 1 → TruthValue) =>
    |(2 * (v 0 : ℝ) - 1) / (4 * squareScale 3)|)
    (by fun_prop) (fun _ => hilbertInnerFormula 1 2)

private def body : Formula language bodyContext := absInner.substitute swapPair

/-- A bounded encoding of the supremum of the absolute Hilbert inner product
against the signed first row on the rational unit ball. -/
def rowTest : BanachPredicate UnitContext :=
  fun M a => ⨆ e : SignedFirstRow M, body.realize M.pre (secondCons M.pre e.val.val a)

theorem rowTest_definable : UniformlyDefinable rowTest :=
  uniformlyDefinable_signedFirstRowSup _ (uniformlyDefinable_formula body)

private theorem inner_row_pair (i : ℕ) (p : CellGraph.Cell ℕ) :
    ⟪(rowPoint i).toHilbert, (pairVector p).toHilbert⟫ =
      if p.row = i then (1 : ℝ) / 2 else 0 := by
  rw [ConcreteEdgeDistance.inner_pairVector_right, rowPoint, Y.toHilbert_smul, xInY_toHilbert,
    WithLp.smul_fst, WithLp.smul_snd, xVector_fst, xVector_snd, smul_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVector_apply]
  rw [show (0 : RealL2) p.col = 0 from rfl, add_zero]
  by_cases hi : p.row = i
  · simp only [hi, if_pos, mul_one]
    rw [div_div, Real.mul_self_sqrt (by norm_num)]
  · simp [hi, Ne.symm hi]

private theorem body_on_signed (i : ℕ) (e : Edge concreteModel) (p : CellGraph.Cell ℕ)
    (he : (e.val : RationalNormBall Y 2).val = pairVector p ∨
      (e.val : RationalNormBall Y 2).val = -pairVector p) :
    body.realize concreteY (secondCons concreteY e.val (rowInput i)) =
      encode (if p.row = i then 1 / 2 else 0) := by
  rw [body, Formula.realize_substitute]
  let a : concreteY.Assignment (pairContext 1 2) := fun j =>
    (swapPair (.ofIndex j)).realize concreteY (secondCons concreteY e.val (rowInput i))
  change absInner.realize concreteY a = _
  unfold absInner
  rw [eval_composeClamped]
  change encode (|(2 * ((hilbertInnerFormula 1 2).realize concreteY a : ℝ) - 1) /
      (4 * squareScale 3)|) = _
  rw [show (3 : ℚ≥0) = 1 + 2 by norm_num, eval_hilbertInnerFormula,
    hilbertInnerValue_Y 1 2 (by norm_num)]
  change encode |⟪(rowPoint i).toHilbert, (e.val : RationalNormBall Y 2).val.toHilbert⟫| = _
  rcases he with he | he
  · rw [he, inner_row_pair]
    split_ifs <;> norm_num
  · rw [he, Y.toHilbert_neg, inner_neg_right, abs_neg, inner_row_pair]
    split_ifs <;> norm_num

private def firstEdge : SignedFirstRow concreteModel := by
  let p : CellGraph.Cell ℕ := ⟨0,1,by decide⟩
  let s : SignedVector := ⟨pairVector p, p, Or.inl rfl⟩
  let e := (signedEquiv : Edge concreteModel ≃ SignedVector).symm s
  exact ⟨e,(concrete_signedFirstRow_iff e).mpr ⟨p,rfl,Or.inl rfl⟩⟩

theorem rowTest_value (i : ℕ) :
    rowTest concreteModel (rowInput i) = encode (if i = 0 then 1 / 2 else 0) := by
  have he (e : SignedFirstRow concreteModel) :
      body.realize concreteY (secondCons concreteY e.val.val (rowInput i)) =
        encode (if i = 0 then 1 / 2 else 0) := by
    obtain ⟨p,hp,hs⟩ := (concrete_signedFirstRow_iff e.val).mp e.property
    rw [body_on_signed i e.val p hs, hp]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  apply le_antisymm
  · exact iSup_le (fun e => (he e).le)
  · exact (he firstEdge).ge.trans (le_iSup (fun e : SignedFirstRow concreteModel =>
      body.realize concreteY (secondCons concreteY e.val.val (rowInput i))) firstEdge)

theorem exists_separating_formula :
    ∃ φ : Formula language UnitContext,
      1 / 4 < (φ.realize concreteY (rowInput 0) : ℝ) - (φ.realize concreteY (rowInput 1) : ℝ) := by
  obtain ⟨φ,hφ⟩ := rowTest_definable (1/8) (by norm_num)
  have h₀ := hφ concreteModel (rowInput 0)
  have h₁ := hφ concreteModel (rowInput 1)
  rw [rowTest_value] at h₀ h₁
  norm_num [encode] at h₀ h₁
  have h₀' : |(1/2 : ℝ) - (φ.realize concreteY (rowInput 0) : ℝ)| < 1/8 := h₀
  have h₁' : |(φ.realize concreteY (rowInput 1) : ℝ)| < 1/8 := h₁
  exact ⟨φ, by linarith [(abs_lt.mp h₀').2,(abs_lt.mp h₁').2]⟩

end
end YTheoryNIP.QuantifierElimination
