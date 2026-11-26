import ContinuousLogic.Syntax.FiniteQuantification
import ContinuousLogic.Condition

/-!
# Universal exact conditions

This supplies the finite universal-closure operation needed to compile
recursive equational axiom schemes into literal closed conditions.
-/

namespace ContinuousLogic

noncomputable section

namespace Formula

universe u v w x

/-- Bind every variable of a finite context by a supremum quantifier. -/
def iSupAll {L : Signature.{u, v, w}} :
    {arity : ℕ} → (domain : Context L arity) →
      Formula L domain → Formula.Sentence L
  | 0, domain, formula =>
      formula.substitute (emptySubstitution domain)
  | arity + 1, domain, formula =>
      let tail : Context L arity := fun i ↦ domain i.succ
      iSupAll tail (.iSup (domain 0)
        (formula.substitute (splitSubstitution domain)))

/-- Every value of a formula is bounded by its finite universal closure. -/
theorem realize_le_iSupAll_sentenceValue {L : Signature.{u, v, w}}
    {arity : ℕ} (domain : Context L arity) (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    formula.realize M assignment ≤
      (formula.iSupAll domain).sentenceValue M := by
  induction arity with
  | zero =>
      have hempty : assignment = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _
      subst hempty
      rw [iSupAll, Formula.sentenceValue, Formula.realize_substitute]
      apply le_of_eq
      apply congrArg (formula.realize M)
      exact Subsingleton.elim _ _
  | succ arity induction =>
      let tail : Context L arity := fun i ↦ domain i.succ
      let body : Formula L (Context.cons (domain 0) tail) :=
        formula.substitute (splitSubstitution domain)
      let tailAssignment : M.Assignment tail := fun i ↦ assignment i.succ
      change formula.realize M assignment ≤
        ((Formula.iSup (domain 0) body).iSupAll tail).sentenceValue M
      calc
        formula.realize M assignment =
            body.realize M (Fin.cons (assignment 0) tailAssignment) := by
          simp only [body, Formula.realize_substitute]
          apply congrArg (formula.realize M)
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl
        _ ≤ (⨆ value : M.Carrier (domain 0),
            body.realize M (Fin.cons value tailAssignment)) :=
          le_iSup (fun value : M.Carrier (domain 0) ↦
            body.realize M (Fin.cons value tailAssignment)) (assignment 0)
        _ = (Formula.iSup (domain 0) body).realize M tailAssignment := rfl
        _ ≤ ((Formula.iSup (domain 0) body).iSupAll tail).sentenceValue M :=
          induction tail (Formula.iSup (domain 0) body) tailAssignment

/-- A finite universal closure is true exactly when its body is true at every
assignment. -/
theorem iSupAll_sentenceValue_eq_trueValue_iff
    {L : Signature.{u, v, w}} {arity : ℕ}
    (domain : Context L arity) (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) :
    (formula.iSupAll domain).sentenceValue M = trueValue ↔
      ∀ assignment : M.Assignment domain,
        formula.realize M assignment = trueValue := by
  constructor
  · intro huniversal assignment
    apply le_antisymm
    · rw [← huniversal]
      exact realize_le_iSupAll_sentenceValue domain formula M assignment
    · exact bot_le
  · intro hall
    induction arity with
    | zero =>
        let assignment : M.Assignment domain := fun i ↦ Fin.elim0 i
        rw [iSupAll, Formula.sentenceValue, Formula.realize_substitute]
        convert hall assignment using 1
        apply congrArg (formula.realize M)
        exact Subsingleton.elim _ _
    | succ arity induction =>
        let tail : Context L arity := fun i ↦ domain i.succ
        let body : Formula L (Context.cons (domain 0) tail) :=
          formula.substitute (splitSubstitution domain)
        change ((Formula.iSup (domain 0) body).iSupAll tail).sentenceValue M =
          trueValue
        apply induction tail (Formula.iSup (domain 0) body)
        intro tailAssignment
        change (⨆ value : M.Carrier (domain 0),
          body.realize M (Fin.cons value tailAssignment)) = trueValue
        apply le_antisymm
        · apply iSup_le
          intro value
          let assignment : M.Assignment domain :=
            fun i ↦ Fin.cases value (fun j ↦ tailAssignment j) i
          rw [show body.realize M (Fin.cons value tailAssignment) =
              formula.realize M assignment by
            simp only [body, Formula.realize_substitute]
            apply congrArg (formula.realize M)
            funext i
            cases i using Fin.cases with
            | zero => rfl
            | succ i => rfl]
          exact (hall assignment).le
        · exact bot_le

/-- Scale a formula value by one fixed truth value. -/
def scale {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (weight : TruthValue)
    (formula : Formula L domain) : Formula L domain :=
  .connective (Connective.mulLeft weight) (fun _ ↦ formula)

@[simp]
theorem realize_scale {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (weight : TruthValue)
    (formula : Formula L domain) (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment domain) :
    (formula.scale weight).realize M assignment =
      TruthValue.product weight (formula.realize M assignment) :=
  rfl

/-- The pointwise truth-value distance between two formulas in the same
context. -/
def valueDistance {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain) :
    Formula L domain :=
  .connective Connective.truthValueDistance ![left, right]

@[simp]
theorem realize_valueDistance {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    (valueDistance left right).realize M assignment =
      TruthValue.metricDistance (left.realize M assignment)
        (right.realize M assignment) :=
  rfl

/-- The pointwise positive difference whose zero set says that the first
formula value is at most the second. -/
def leDefect {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain) :
    Formula L domain :=
  .connective Connective.positiveDifference ![left, right]

@[simp]
theorem realize_leDefect {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    (leDefect left right).realize M assignment =
      TruthValue.positiveDifference (left.realize M assignment)
        (right.realize M assignment) :=
  rfl

/-- The pointwise arithmetic mean of two formula values. -/
def average {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain) :
    Formula L domain :=
  .connective Connective.average ![left, right]

@[simp]
theorem realize_average {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    (average left right).realize M assignment =
      TruthValue.average (left.realize M assignment)
        (right.realize M assignment) :=
  rfl

end Formula

/-- Compile a formula with finitely many free variables into the closed exact
condition asserting that it vanishes at every assignment. -/
def universalExactCondition {L : Signature.{u, v, w}} {arity : ℕ}
    (domain : Context L arity) (formula : Formula L domain) :
    ClosedCondition L :=
  ClosedCondition.exact (formula.iSupAll domain)

theorem universalExactCondition_satisfiedBy_iff
    {L : Signature.{u, v, w}} {arity : ℕ}
    (domain : Context L arity) (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) :
    (universalExactCondition domain formula).SatisfiedBy M ↔
      ∀ assignment : M.Assignment domain,
        formula.realize M assignment = trueValue := by
  rw [universalExactCondition, ClosedCondition.exact_satisfiedBy_iff,
    Formula.iSupAll_sentenceValue_eq_trueValue_iff]

/-- Compile equality of two same-context formula values into one literal
universally closed exact condition. -/
def universalFormulaEquationCondition
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain) :
    ClosedCondition L :=
  universalExactCondition domain (Formula.valueDistance left right)

theorem universalFormulaEquationCondition_satisfiedBy_iff
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) :
    (universalFormulaEquationCondition left right).SatisfiedBy M ↔
      ∀ assignment : M.Assignment domain,
        left.realize M assignment = right.realize M assignment := by
  rw [universalFormulaEquationCondition,
    universalExactCondition_satisfiedBy_iff]
  simp only [Formula.realize_valueDistance,
    TruthValue.metricDistance_eq_trueValue_iff]

/-- Compile a pointwise inequality between two same-context formula values
into one literal universally closed exact condition. -/
def universalFormulaLeCondition
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain) :
    ClosedCondition L :=
  universalExactCondition domain (Formula.leDefect left right)

theorem universalFormulaLeCondition_satisfiedBy_iff
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (left right : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) :
    (universalFormulaLeCondition left right).SatisfiedBy M ↔
      ∀ assignment : M.Assignment domain,
        left.realize M assignment ≤ right.realize M assignment := by
  rw [universalFormulaLeCondition,
    universalExactCondition_satisfiedBy_iff]
  simp only [Formula.realize_leDefect,
    TruthValue.positiveDifference_eq_trueValue_iff]

/-- Normalized distance is true (zero in the truth-value convention) exactly
at zero pseudometric distance. -/
theorem normalizedDistance_eq_trueValue_iff
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) (left right : M.Carrier sort) :
    normalizedDistance M sort left right = trueValue ↔
      nndist left right = 0 := by
  rw [Subtype.ext_iff]
  simp only [normalizedDistance_coe, trueValue_coe]
  norm_cast
  simp [div_eq_zero_iff, L.metricBound_ne_zero sort]

/-- The literal universal condition asserting equality, up to the ambient
pseudometric, of two same-sorted terms. -/
def universalTermEquationCondition {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} {sort : L.SortType}
    (left right : Term L domain sort) : ClosedCondition L :=
  universalExactCondition domain (.distance left right)

theorem universalTermEquationCondition_satisfiedBy_iff
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} {sort : L.SortType}
    (left right : Term L domain sort) (M : Prestructure.{u, v, w, x} L) :
    (universalTermEquationCondition left right).SatisfiedBy M ↔
      ∀ assignment : M.Assignment domain,
        nndist (left.realize M assignment) (right.realize M assignment) = 0 := by
  rw [universalTermEquationCondition,
    universalExactCondition_satisfiedBy_iff]
  constructor
  · intro hall assignment
    exact (normalizedDistance_eq_trueValue_iff M sort _ _).mp (hall assignment)
  · intro hall assignment
    exact (normalizedDistance_eq_trueValue_iff M sort _ _).mpr (hall assignment)

end


end ContinuousLogic
