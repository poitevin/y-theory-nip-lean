import YTheoryNIP.OrderInterpretation

/-! Restriction of definable quantification to the signed first row. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples
open scoped NNReal Classical FirstOrder

noncomputable section

universe u

def SignedFirstRow (M : SecondBallModel.{u}) :=
  {e : Edge M // CellGraph.thetaFirstRow.Realize ![classOfEdge M e]}

private def rowAssignment {k : ℕ} {Γ : Context language k}
    (t : BallTerm Γ (2 : ℚ≥0)) : Fin 1 ⊕ Fin 0 → BallTerm Γ (2 : ℚ≥0) :=
  Sum.elim (fun _ => t) Fin.elim0

/-- On an edge this predicate is one on the signed first row and zero elsewhere. -/
def signedFirstRowPredicate {k : ℕ} {Γ : Context language k} (t : BallTerm Γ (2 : ℚ≥0)) :
    BanachPredicate.{u} Γ :=
  translate CellGraph.thetaFirstRow (rowAssignment t)

theorem signedFirstRowPredicate_definable {k : ℕ} {Γ : Context language k}
    (t : BallTerm Γ (2 : ℚ≥0)) : UniformlyDefinable.{u} (signedFirstRowPredicate t) :=
  translate_uniformlyDefinable _ _

theorem signedFirstRowPredicate_on_edge {k : ℕ} {Γ : Context language k}
    (t : BallTerm Γ (2 : ℚ≥0)) (M : SecondBallModel.{u})
    (a : M.pre.Assignment Γ) (e : Edge M) (ht : t.realize M.pre a = e.val) :
    signedFirstRowPredicate t M a = bit (CellGraph.thetaFirstRow.Realize ![classOfEdge M e]) := by
  have h := translate_agrees CellGraph.thetaFirstRow (rowAssignment t) M a (fun _ => e)
    Fin.elim0 (by
      intro i
      rcases i with i | i
      · exact ht
      · exact i.elim0)
  have hv : (classOfEdge M ∘ fun _ : Fin 1 => e) = ![classOfEdge M e] := by
    funext i
    fin_cases i
    rfl
  rw [hv] at h
  exact h

private def selector : Connective 2 :=
  Connective.ofContinuous (fun v => min (v 0) (v 1))
    ((continuous_apply 0).min (continuous_apply 1))

/-- Suprema of definable predicates over the signed first row are uniformly definable. -/
theorem uniformlyDefinable_signedFirstRowSup {k : ℕ} {Γ : Context language k}
    (P : BanachPredicate.{u} (Context.cons (2 : ℚ≥0) Γ)) (hP : UniformlyDefinable.{u} P) :
    UniformlyDefinable
      (fun M a => ⨆ e : SignedFirstRow M, P M (secondCons M.pre e.val.val a)) := by
  let χ : BanachPredicate.{u} (Context.cons (2 : ℚ≥0) Γ) :=
    signedFirstRowPredicate (.variable (.ofIndex 0))
  let Q : Fin 2 → BanachPredicate.{u} (Context.cons (2 : ℚ≥0) Γ) := ![χ, P]
  have hQ : ∀ i, UniformlyDefinable.{u} (Q i) := by
    intro i
    fin_cases i
    · exact signedFirstRowPredicate_definable _
    · exact hP
  have h := uniformlyDefinable_restrictedSup _ (uniformlyDefinable_connective selector Q hQ)
  convert h using 1
  funext M a
  apply le_antisymm
  · apply iSup_le
    intro e
    apply (le_iSup (fun z : Edge M => selector (fun i => Q i M
      (secondCons M.pre z.val a))) e.val).trans'
    change P M (secondCons M.pre e.val.val a) ≤ min
      (χ M (secondCons M.pre e.val.val a)) (P M (secondCons M.pre e.val.val a))
    rw [show χ M (secondCons M.pre e.val.val a) = falseValue from
      (signedFirstRowPredicate_on_edge _ M _ e.val rfl).trans (if_pos e.property)]
    exact le_min le_top le_rfl
  · apply iSup_le
    intro e
    change min (χ M (secondCons M.pre e.val a)) (P M (secondCons M.pre e.val a)) ≤ _
    by_cases he : CellGraph.thetaFirstRow.Realize ![classOfEdge M e]
    · exact (min_le_right _ _).trans (le_iSup (fun z : SignedFirstRow M =>
        P M (secondCons M.pre z.val.val a)) ⟨e,he⟩)
    · rw [show χ M (secondCons M.pre e.val a) = trueValue from
        (signedFirstRowPredicate_on_edge _ M _ e rfl).trans (if_neg he)]
      exact (min_le_left _ _).trans bot_le

open SignedQuotient in
theorem concrete_signedFirstRow_iff (e : Edge concreteModel) :
    CellGraph.thetaFirstRow.Realize ![classOfEdge concreteModel e] ↔
      ∃ p : CellGraph.Cell ℕ, p.row = 0 ∧
        ((e.val : RationalNormBall NormFormula.HalfGraph.Y 2).val = pairVector p ∨
          (e.val : RationalNormBall NormFormula.HalfGraph.Y 2).val = -pairVector p) := by
  have h := concreteQuotientIso.toElementaryEmbedding.map_formula CellGraph.thetaFirstRow
    ![classOfEdge concreteModel e]
  have hmap : concreteQuotientIso ∘ (![classOfEdge concreteModel e] :
      Fin 1 → IntrinsicSignClass concreteModel) = ![Quotient.mk signSetoid (signedEquiv e)] := by
    funext i
    fin_cases i
    rfl
  change CellGraph.thetaFirstRow.Realize (concreteQuotientIso ∘
    ![classOfEdge concreteModel e]) ↔ _ at h
  rw [hmap] at h
  have hc (p : CellGraph.Cell ℕ) (hp : (signedEquiv e).val = pairVector p ∨
      (signedEquiv e).val = -pairVector p) :
      (Quotient.mk signSetoid (signedEquiv e) : SignClass) = classOf p :=
    Quotient.sound hp
  constructor
  · intro hr
    obtain ⟨p,hp⟩ := (signedEquiv e).property
    refine ⟨p,ConcreteOrder.firstRow_on_class p |>.mp ?_,hp⟩
    rw [← hc p hp]
    exact h.mpr hr
  · rintro ⟨p,hp,he⟩
    apply h.mp
    rw [hc p he]
    exact (ConcreteOrder.firstRow_on_class p).mpr hp

end
end YTheoryNIP.IntrinsicFormula
