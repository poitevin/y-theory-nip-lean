import YTheoryNIP.QuantifierEliminationWitness
import ContinuousLogic.Elementary.Universe

/-! Failure of quantifier elimination in the pure language and the expansion by h and q. -/

namespace YTheoryNIP.QuantifierElimination

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open NormFormula.HalfGraph
open scoped NNReal

noncomputable section

/-- A syntactic quantifier-free fragment of the actual continuous formula type. -/
def IsQuantifierFree {L : Signature.{0,0,0}} {k : ℕ} {Γ : Context L k} :
    Formula L Γ → Prop
  | .distance .. | .predicate .. | .constant .. => True
  | .connective _ children => ∀ i, IsQuantifierFree (children i)
  | .iSup .. | .iInf .. => False

/-- There is one unary Hilbert-norm and one unary seminorm symbol per ball sort. -/
inductive ExpandedPredicate : {n : ℕ} → (Fin n → ℚ≥0) → Type
  | hilbert (r : ℚ≥0) : ExpandedPredicate (fun _ : Fin 1 => r)
  | seminorm (r : ℚ≥0) : ExpandedPredicate (fun _ : Fin 1 => r)

/-- The pure rational-ball operations with the two named normalized norms. -/
def expandedLanguage : Signature.{0,0,0} where
  SortType := ℚ≥0
  Function := RationalBallFunction
  Predicate := ExpandedPredicate
  metricBound := language.metricBound
  metricBound_pos := language.metricBound_pos
  functionModulus := language.functionModulus
  functionModulus_continuous := language.functionModulus_continuous
  predicateModulus := fun _ => DistanceControl.id
  predicateModulus_continuous := fun _ => DistanceControl.continuous_id

private def normalized (p : Seminorm ℝ HilbertSpace) (hp : ∀ z, p z ≤ yNorm z)
    {r : ℚ≥0} (x : RationalNormBall Y r) : TruthValue :=
  ⟨p x.val.toHilbert / ((r : ℝ) + 1),
    div_nonneg (apply_nonneg _ _) (by positivity),
    (div_le_one₀ (by positivity)).mpr ((hp _).trans (x.property.trans (by linarith)))⟩

private theorem normalized_control (p : Seminorm ℝ HilbertSpace) (hp : ∀ z, p z ≤ yNorm z)
    {r : ℚ≥0} (x y : RationalNormBall Y r) :
    nndist (normalized p hp x) (normalized p hp y) ≤ nndist x y := by
  have hsub (a b : HilbertSpace) : p a - p b ≤ p (a - b) := by
    have h := map_add_le_add p (a - b) b
    rw [sub_add_cancel] at h
    linarith
  have hab : |p x.val.toHilbert - p y.val.toHilbert| ≤ p (x.val - y.val).toHilbert := by
    rw [abs_le]
    change -(p (x.val.toHilbert - y.val.toHilbert)) ≤ p x.val.toHilbert - p y.val.toHilbert ∧
      p x.val.toHilbert - p y.val.toHilbert ≤ p (x.val.toHilbert - y.val.toHilbert)
    refine ⟨?_,hsub _ _⟩
    have h := hsub y.val.toHilbert x.val.toHilbert
    have hn : p (y.val.toHilbert - x.val.toHilbert) = p (x.val.toHilbert - y.val.toHilbert) := by
      calc
        _ = p (-(x.val.toHilbert - y.val.toHilbert)) := by rw [neg_sub]
        _ = _ := map_neg_eq_map p _
    rw [hn] at h
    linarith
  rw [← NNReal.coe_le_coe, coe_nndist, coe_nndist]
  change |p x.val.toHilbert / ((r : ℝ) + 1) - p y.val.toHilbert / ((r : ℝ) + 1)| ≤
    dist x.val y.val
  have hr : 0 ≤ (r : ℝ) := by positivity
  have hpos : 0 < (r : ℝ) + 1 := by linarith
  rw [← sub_div, abs_div, abs_of_pos hpos, dist_eq_norm]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans
    (hab.trans (hp _))

private abbrev hilbertSeminorm : Seminorm ℝ HilbertSpace := normSeminorm ℝ HilbertSpace

private def interpretPredicate :
    {n : ℕ} → {dom : Context expandedLanguage n} →
      ExpandedPredicate dom → Assignment concreteY.Carrier dom → TruthValue
  | _, _, .hilbert _, a => normalized hilbertSeminorm norm_le_yNorm (a 0)
  | _, _, .seminorm _, a => normalized qSeminorm qSeminorm_le_yNorm (a 0)

/-- The concrete model with the manuscript's h and q, encoded by division by
the radius plus one on each sort. -/
def expandedY : Prestructure expandedLanguage where
  Carrier := concreteY.Carrier
  carrierNonempty := concreteY.carrierNonempty
  carrierPseudoMetric := concreteY.carrierPseudoMetric
  diameter_le := concreteY.diameter_le
  functionInterpretation := concreteY.functionInterpretation
  function_control := concreteY.function_control
  predicateInterpretation := interpretPredicate
  predicate_control := by
    intro n dom p a b
    cases p with
    | hilbert r =>
      exact (normalized_control hilbertSeminorm norm_le_yNorm (a 0) (b 0)).trans
        (nndist_le_tupleNNDist (L := expandedLanguage) _ a b 0)
    | seminorm r =>
      exact (normalized_control qSeminorm qSeminorm_le_yNorm (a 0) (b 0)).trans
        (nndist_le_tupleNNDist (L := expandedLanguage) _ a b 0)

private def eraseTerm {k : ℕ} {Γ : Context expandedLanguage k} {r : expandedLanguage.SortType} :
    Term expandedLanguage Γ r → BallTerm Γ r
  | .variable v => .variable (match v with | .ofIndex i => .ofIndex i)
  | .func f args => .func f (fun i => eraseTerm (args i))

private theorem eraseTerm_eval {k : ℕ} {Γ : Context expandedLanguage k} {r : expandedLanguage.SortType}
    (t : Term expandedLanguage Γ r) (a : expandedY.Assignment Γ) :
    t.realize expandedY a = (eraseTerm t).realize concreteY a := by
  induction t with
  | «variable» v => cases v; rfl
  | func f args ih =>
    change expandedY.functionInterpretation f _ = concreteY.functionInterpretation f _
    exact congrArg (concreteY.functionInterpretation f) (funext ih)

private def liftTerm {k : ℕ} {Γ : Context language k} {r : language.SortType} :
    BallTerm Γ r → Term expandedLanguage Γ r
  | .variable v => .variable (match v with | .ofIndex i => .ofIndex i)
  | .func f args => .func f (fun i => liftTerm (args i))

private theorem liftTerm_eval {k : ℕ} {Γ : Context language k} {r : language.SortType}
    (t : BallTerm Γ r) (a : concreteY.Assignment Γ) :
    (liftTerm t).realize expandedY a = t.realize concreteY a := by
  induction t with
  | «variable» v => cases v; rfl
  | func f args ih =>
    change expandedY.functionInterpretation f _ = concreteY.functionInterpretation f _
    exact congrArg (concreteY.functionInterpretation f) (funext ih)

/-- Regard a pure formula as an expanded-language formula. -/
def liftFormula {k : ℕ} {Γ : Context language k} :
    Formula language Γ → Formula expandedLanguage Γ
  | .distance t u => .distance (liftTerm t) (liftTerm u)
  | .predicate p _ => nomatch p
  | .constant v => .constant v
  | .connective g children => .connective g (fun i => liftFormula (children i))
  | .iSup r body => .iSup r (liftFormula body)
  | .iInf r body => .iInf r (liftFormula body)

theorem liftFormula_eval {k : ℕ} {Γ : Context language k}
    (φ : Formula language Γ) (a : concreteY.Assignment Γ) :
    (liftFormula φ).realize expandedY a = φ.realize concreteY a := by
  induction φ with
  | distance t u =>
    simp only [liftFormula, Formula.realize, liftTerm_eval]
    rfl
  | predicate p _ => nomatch p
  | constant _ => rfl
  | connective _ _ ih =>
    simp only [liftFormula, Formula.realize]
    congr 1
    funext i
    exact ih i a
  | iSup _ _ ih =>
    simp only [liftFormula, Formula.realize]
    congr 1
    funext x
    exact ih _
  | iInf _ _ ih =>
    simp only [liftFormula, Formula.realize]
    congr 1
    funext x
    exact ih _

private def termScalar {r : ℚ≥0} : BallTerm UnitContext r → ℝ
  | .variable _ => 1
  | .func (.inclusion _) args => termScalar (args 0)
  | .func (.zero _) _ => 0
  | .func (.neg _) args => -termScalar (args 0)
  | .func (.add _ _) args => termScalar (args 0) + termScalar (args 1)
  | .func (.smul q _) args => (q : ℝ) * termScalar (args 0)

private theorem eval_termScalar {r : language.SortType} (t : BallTerm UnitContext r) (i : ℕ) :
    (t.realize concreteY (rowInput i)).val = termScalar t • rowPoint i := by
  induction t with
  | «variable» v =>
    cases v with
    | ofIndex j => change rowPoint i = (1 : ℝ) • _; rw [one_smul]
  | func f args ih =>
    cases f with
    | inclusion h =>
      change ((args 0).realize concreteY (rowInput i)).val = _
      exact ih 0
    | zero r =>
      change (0 : Y) = (0 : ℝ) • _
      rw [zero_smul]
    | neg r =>
      change -((args 0).realize concreteY (rowInput i)).val = (-termScalar (args 0)) • _
      rw [ih 0,neg_smul]
    | add r s =>
      change ((args 0).realize concreteY (rowInput i)).val +
        ((args 1).realize concreteY (rowInput i)).val =
        (termScalar (args 0) + termScalar (args 1)) • _
      rw [ih 0, ih 1,add_smul]
    | smul q r =>
      change (q : ℝ) • ((args 0).realize concreteY (rowInput i)).val =
        ((q : ℝ) * termScalar (args 0)) • _
      rw [ih 0,mul_smul]

private theorem distance_agrees {r : ℚ≥0} (t u : BallTerm UnitContext r) :
    (Formula.distance t u).realize concreteY (rowInput 0) =
      (Formula.distance t u).realize concreteY (rowInput 1) := by
  apply Subtype.ext
  rw [Formula.realize.eq_def, Formula.realize.eq_def, normalizedDistance_coe,
    normalizedDistance_coe, NNReal.coe_div, NNReal.coe_div, coe_nndist, coe_nndist]
  change dist (t.realize concreteY (rowInput 0)).val (u.realize concreteY (rowInput 0)).val / _ =
    dist (t.realize concreteY (rowInput 1)).val (u.realize concreteY (rowInput 1)).val / _
  rw [eval_termScalar, eval_termScalar, eval_termScalar, eval_termScalar, dist_eq_norm, dist_eq_norm,
    ← sub_smul, ← sub_smul, norm_smul, norm_smul, norm_rowPoint, norm_rowPoint]

private theorem formula_agrees {L : Signature.{0,0,0}} {k : ℕ} {Γ : Context L k}
    (M : Prestructure.{0,0,0,0} L) (φ : Formula L Γ) (h : IsQuantifierFree φ)
    (a b : M.Assignment Γ)
    (hd : ∀ {r} (t u : Term L Γ r),
      (Formula.distance t u).realize M a = (Formula.distance t u).realize M b)
    (hp : ∀ {n dom} (p : L.Predicate (arity := n) dom) (t : ∀ i, Term L Γ (dom i)),
      (Formula.predicate p t).realize M a = (Formula.predicate p t).realize M b) :
    φ.realize M a = φ.realize M b := by
  induction φ with
  | distance t u => exact hd t u
  | predicate p t => exact hp p t
  | constant _ => rfl
  | connective g args ih =>
    simp only [Formula.realize]
    congr 1
    funext i
    exact ih i (h i) a b hd hp
  | iSup r body ih => exact h.elim
  | iInf r body ih => exact h.elim

/-- The two vectors agree on every quantifier-free parameter-free formula
of the pure language in the unit-ball variable. -/
theorem pure_qf_agrees (φ : Formula language UnitContext) (h : IsQuantifierFree φ) :
    φ.realize concreteY (rowInput 0) = φ.realize concreteY (rowInput 1) :=
  formula_agrees concreteY φ h _ _ (fun t u => distance_agrees t u) (fun p => nomatch p)

/-- They also agree on every quantifier-free formula in the expansion. -/
theorem expanded_qf_agrees (φ : Formula expandedLanguage UnitContext) (h : IsQuantifierFree φ) :
    φ.realize expandedY (rowInput 0) = φ.realize expandedY (rowInput 1) := by
  apply formula_agrees expandedY φ h
  · intro r t u
    simp only [Formula.realize, eraseTerm_eval]
    exact distance_agrees (eraseTerm t) (eraseTerm u)
  · intro n dom p t
    cases p with
    | hilbert r =>
      apply Subtype.ext
      change ‖((t 0).realize expandedY (rowInput 0)).val.toHilbert‖ / ((r : ℝ) + 1) =
        ‖((t 0).realize expandedY (rowInput 1)).val.toHilbert‖ / ((r : ℝ) + 1)
      rw [eraseTerm_eval, eraseTerm_eval, eval_termScalar, eval_termScalar, Y.toHilbert_smul,
        Y.toHilbert_smul, norm_smul, norm_smul, hilbert_norm_rowPoint, hilbert_norm_rowPoint]
    | seminorm r =>
      apply Subtype.ext
      change qSeminorm ((t 0).realize expandedY (rowInput 0)).val.toHilbert / ((r : ℝ) + 1) =
        qSeminorm ((t 0).realize expandedY (rowInput 1)).val.toHilbert / ((r : ℝ) + 1)
      rw [eraseTerm_eval, eraseTerm_eval, eval_termScalar, eval_termScalar, Y.toHilbert_smul,
        Y.toHilbert_smul, map_smul_eq_mul, map_smul_eq_mul, q_rowPoint, q_rowPoint]

private theorem obstruction (φ : Formula language UnitContext)
    (ψ : concreteY.Assignment UnitContext → TruthValue)
    (hφ : 1 / 4 < (φ.realize concreteY (rowInput 0) : ℝ) - (φ.realize concreteY (rowInput 1) : ℝ))
    (hψ : ψ (rowInput 0) = ψ (rowInput 1)) :
    ∃ x : concreteY.Assignment UnitContext,
      (1 / 8 : ℝ) < |(φ.realize concreteY x : ℝ) - (ψ x : ℝ)| := by
  by_contra! h
  have h₀ := (abs_le.mp (h (rowInput 0))).2
  have h₁ := (abs_le.mp (h (rowInput 1))).1
  rw [hψ] at h₀
  linarith

/-- A pure formula has a fixed positive uniform approximation gap from
all quantifier-free pure formulas, already on the concrete model. -/
theorem no_qe_pure :
    ∃ φ : Formula language UnitContext, ∀ ψ : Formula language UnitContext, IsQuantifierFree ψ →
      ∃ x : concreteY.Assignment UnitContext,
        (1 / 8 : ℝ) < |(φ.realize concreteY x : ℝ) - (ψ.realize concreteY x : ℝ)| := by
  obtain ⟨φ,hφ⟩ := exists_separating_formula
  exact ⟨φ,fun ψ hψ => obstruction φ (ψ.realize concreteY) hφ (pure_qf_agrees ψ hψ)⟩

/-- The same pure formula has a fixed positive gap even with h and q named. -/
theorem no_qe_expanded :
    ∃ φ : Formula expandedLanguage UnitContext, ∀ ψ : Formula expandedLanguage UnitContext,
      IsQuantifierFree ψ → ∃ x : expandedY.Assignment UnitContext,
        (1 / 8 : ℝ) < |(φ.realize expandedY x : ℝ) - (ψ.realize expandedY x : ℝ)| := by
  obtain ⟨φ,hφ⟩ := exists_separating_formula
  refine ⟨liftFormula φ, fun ψ hψ => ?_⟩
  obtain ⟨x,hx⟩ := obstruction φ (ψ.realize expandedY) hφ (expanded_qf_agrees ψ hψ)
  exact ⟨x,by rwa [liftFormula_eval]⟩

universe u

/-- Every parameter-free formula admits uniform quantifier-free approximations
on the models of the theory in the specified carrier universe. -/
def UniformQuantifierElimination {L : Signature.{0,0,0}} (T : Theory L) : Prop :=
  ∀ {k : ℕ} {Γ : Context L k} (φ : Formula L Γ) (ε : ℝ), 0 < ε →
    ∃ ψ : Formula L Γ, IsQuantifierFree ψ ∧
      ∀ (M : Prestructure.{0,0,0,u} L), T.Models M →
        ∀ a : M.Assignment Γ, |(φ.realize M a : ℝ) - (ψ.realize M a : ℝ)| < ε

private theorem theoryObstruction {L : Signature.{0,0,0}} {k : ℕ} {Γ : Context L k}
    (M : Prestructure.{0,0,0,0} L) (φ : Formula L Γ)
    (hφ : ∀ ψ : Formula L Γ, IsQuantifierFree ψ → ∃ a : M.Assignment Γ,
      (1 / 8 : ℝ) < |(φ.realize M a : ℝ) - (ψ.realize M a : ℝ)|) :
    ¬ UniformQuantifierElimination.{u} (Theory.completeTheory M) := by
  intro h
  obtain ⟨ψ, hψ, happ⟩ := h φ (1 / 8) (by norm_num)
  obtain ⟨a, ha⟩ := hφ ψ hψ
  let lift := Prestructure.universeLiftElementaryEmbedding.{0,0,0,0,u} M
  have modelsLift := (lift.models_iff (Theory.completeTheory M)).mp (Theory.models_completeTheory M)
  have h := happ _ modelsLift (lift.mapAssignment a)
  rw [← lift.map_formula φ a, ← lift.map_formula ψ a] at h
  exact ha.not_gt h

/-- Appendix A in the pure language. -/
theorem theoryY_no_qe : ¬ UniformQuantifierElimination.{u} theoryY := by
  obtain ⟨φ, hφ⟩ := no_qe_pure
  exact theoryObstruction concreteY φ hφ

/-- Appendix A in the expansion by the Hilbert norm and seminorm. -/
theorem expandedTheory_no_qe :
    ¬ UniformQuantifierElimination.{u} (Theory.completeTheory expandedY) := by
  obtain ⟨φ, hφ⟩ := no_qe_expanded
  exact theoryObstruction expandedY φ hφ

end
end YTheoryNIP.QuantifierElimination
