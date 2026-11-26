import ContinuousLogic.Connective
import ContinuousLogic.Syntax.Term

/-!
# Intrinsically typed continuous formulas

Formulas contain named predicate atoms, the distinguished normalized metric
on every sort, constants, explicitly controlled semantic connectives, and
supremum/infimum quantifiers.  A newly bound variable is placed at index zero.

This module also defines evaluation and proves its exact compatibility with
simultaneous term substitution.  Formula continuity is developed separately.
-/

namespace ContinuousLogic

open scoped NNReal

universe u v w x y

/-- The metric of a bounded sort, normalized to a truth value. -/
noncomputable def normalizedDistance {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (a b : M.Carrier sort) : TruthValue := by
  refine ⟨(nndist a b / L.metricBound sort : ℝ≥0), NNReal.coe_nonneg _, ?_⟩
  exact_mod_cast
    (div_le_one (L.metricBound_pos sort)).2 (M.diameter_le sort a b)

@[simp]
theorem normalizedDistance_coe {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (a b : M.Carrier sort) :
    (normalizedDistance M sort a b : ℝ) =
      (nndist a b / L.metricBound sort : ℝ≥0) :=
  rfl

/-- Equality of normalized metric truth values is exactly equality of the
underlying `nndist`s.  The common positive bound can be cancelled. -/
theorem normalizedDistance_eq_iff_nndist_eq {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (N : Prestructure.{u, v, w, y} L)
    (sort : L.SortType) (a b : M.Carrier sort) (c d : N.Carrier sort) :
    normalizedDistance M sort a b = normalizedDistance N sort c d ↔
      nndist a b = nndist c d := by
  constructor
  · intro h
    have hdiv : nndist a b / L.metricBound sort =
        nndist c d / L.metricBound sort := by
      apply NNReal.coe_injective
      simpa only [NNReal.coe_div, normalizedDistance_coe] using
        congrArg (fun value : TruthValue ↦ (value : ℝ)) h
    exact (div_left_inj' (L.metricBound_ne_zero sort)).mp hdiv
  · intro h
    apply Subtype.ext
    simp only [normalizedDistance_coe]
    rw [h]

/-- Typed formulas over a many-sorted continuous signature. -/
inductive Formula (L : Signature.{u, v, w}) :
    {arity : ℕ} → Context L arity → Type (max u v w)
  | distance {arity : ℕ} {Γ : Context L arity} {sort}
      (left right : Term L Γ sort) : Formula L Γ
  | predicate {arity : ℕ} {Γ : Context L arity} {symbolArity : ℕ} {domain}
      (symbol : L.Predicate (arity := symbolArity) domain)
      (arguments : ∀ i, Term L Γ (domain i)) : Formula L Γ
  | constant {arity : ℕ} {Γ : Context L arity}
      (value : TruthValue) : Formula L Γ
  | connective {arity : ℕ} {Γ : Context L arity} {connectiveArity : ℕ}
      (gate : Connective connectiveArity)
      (children : Fin connectiveArity → Formula L Γ) : Formula L Γ
  | iSup {arity : ℕ} {Γ : Context L arity} (sort : L.SortType) :
      Formula L (Context.cons sort Γ) → Formula L Γ
  | iInf {arity : ℕ} {Γ : Context L arity} (sort : L.SortType) :
      Formula L (Context.cons sort Γ) → Formula L Γ

namespace Formula

/-- Simultaneously substitute terms for all free variables of a formula. -/
@[simp]
def substitute {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (σ : Term.Substitution Γ Δ) :
    Formula L Γ → Formula L Δ
  | .distance left right => .distance (left.substitute σ) (right.substitute σ)
  | .predicate symbol arguments =>
      .predicate symbol (fun i ↦ (arguments i).substitute σ)
  | .constant value => .constant value
  | .connective gate children =>
      .connective gate (fun i ↦ (children i).substitute σ)
  | .iSup sort body => .iSup sort (body.substitute (Term.Substitution.lift sort σ))
  | .iInf sort body => .iInf sort (body.substitute (Term.Substitution.lift sort σ))

/-- Evaluation of a typed formula in a prestructure. -/
@[simp]
noncomputable def realize {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} (M : Prestructure.{u, v, w, x} L) :
    Formula L Γ → M.Assignment Γ → TruthValue
  | .distance (sort := sort) left right, assignment =>
      normalizedDistance M sort (left.realize M assignment) (right.realize M assignment)
  | .predicate symbol arguments, assignment =>
      M.predicateInterpretation symbol
        (fun i ↦ (arguments i).realize M assignment)
  | .constant value, _ => value
  | .connective gate children, assignment =>
      gate fun i ↦ (children i).realize M assignment
  | .iSup sort body, assignment =>
      ⨆ value : M.Carrier sort, body.realize M (Fin.cons value assignment)
  | .iInf sort body, assignment =>
      ⨅ value : M.Carrier sort, body.realize M (Fin.cons value assignment)

/-- Formula evaluation commutes exactly with simultaneous term
substitution. -/
theorem realize_substitute {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (formula : Formula L Γ)
    (M : Prestructure.{u, v, w, x} L) (σ : Term.Substitution Γ Δ)
    (assignment : M.Assignment Δ) :
    (formula.substitute σ).realize M assignment =
      formula.realize M
        (fun i ↦ (σ (.ofIndex i)).realize M assignment) := by
  induction formula generalizing m with
  | distance left right =>
      simp only [substitute, realize, left.realize_substitute,
        right.realize_substitute]
  | predicate symbol arguments =>
      simp only [substitute, realize]
      apply congrArg (M.predicateInterpretation symbol)
      funext i
      exact (arguments i).realize_substitute M σ assignment
  | constant value => rfl
  | connective gate children induction =>
      simp only [substitute, realize]
      apply congrArg gate
      funext i
      exact induction i σ assignment
  | iSup sort body induction =>
      simp only [substitute, realize]
      apply iSup_congr
      intro value
      rw [induction]
      rw [Term.realize_lift_substitution]
  | iInf sort body induction =>
      simp only [substitute, realize]
      apply iInf_congr
      intro value
      rw [induction]
      rw [Term.realize_lift_substitution]

/-- A sentence is a formula with no free variables. -/
abbrev Sentence (L : Signature.{u, v, w}) :=
  Formula L (Context.empty L)

/-- The truth value of a sentence in a prestructure. -/
noncomputable def sentenceValue {L : Signature.{u, v, w}}
    (sentence : Sentence L) (M : Prestructure.{u, v, w, x} L) : TruthValue :=
  sentence.realize M (fun i ↦ Fin.elim0 i)

end Formula

end ContinuousLogic
