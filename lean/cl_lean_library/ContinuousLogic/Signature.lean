import ContinuousLogic.TruthValue

/-!
# Many-sorted continuous signatures

A finite context records the semantic sort of every variable.  Function and
predicate symbols are intrinsically indexed by their input context; functions
also carry an output sort.  Constants are exactly nullary function symbols.

Each sort has a positive metric bound used by the bounded presentation, and
each symbol has a prescribed direct distance control for the sup metric on its
typed tuple of inputs.  Symbol controls are globally continuous so their exact
pointwise inequalities extend to metric completions.  General semantic
connective controls need only the weaker `DistanceControl` axioms.
-/

namespace ContinuousLogic

open scoped NNReal

universe u v w

/-- A many-sorted bounded metric signature with prescribed continuous symbol
controls. -/
structure Signature where
  SortType : Type u
  Function : {arity : ℕ} → (Fin arity → SortType) → SortType → Type v
  Predicate : {arity : ℕ} → (Fin arity → SortType) → Type w
  metricBound : SortType → ℝ≥0
  metricBound_pos : ∀ sort, 0 < metricBound sort
  functionModulus : ∀ {arity domain codomain},
    Function (arity := arity) domain codomain → DistanceControl
  predicateModulus : ∀ {arity domain},
    Predicate (arity := arity) domain → DistanceControl
  functionModulus_continuous : ∀ {arity domain codomain}
    (symbol : Function (arity := arity) domain codomain),
    Continuous (functionModulus symbol).toFun
  predicateModulus_continuous : ∀ {arity domain}
    (symbol : Predicate (arity := arity) domain),
    Continuous (predicateModulus symbol).toFun

/-- A finite typed variable context for a signature. -/
abbrev Context (L : Signature) (arity : ℕ) := Fin arity → L.SortType

namespace Context

/-- The empty variable context. -/
def empty (L : Signature) : Context L 0 :=
  Fin.elim0

/-- Add a new variable at index zero. -/
def cons {L : Signature} (sort : L.SortType) {arity : ℕ}
    (Γ : Context L arity) : Context L (arity + 1) :=
  Fin.cons sort Γ

@[simp]
theorem cons_zero {L : Signature} (sort : L.SortType) {arity : ℕ}
    (Γ : Context L arity) : cons sort Γ 0 = sort :=
  rfl

@[simp]
theorem cons_succ {L : Signature} (sort : L.SortType) {arity : ℕ}
    (Γ : Context L arity) (i : Fin arity) :
    cons sort Γ i.succ = Γ i :=
  rfl

end Context

namespace Signature

/-- Constants of a specified sort are nullary function symbols. -/
abbrev Constant (L : Signature) (sort : L.SortType) :=
  L.Function (arity := 0) (Context.empty L) sort

theorem metricBound_ne_zero (L : Signature) (sort : L.SortType) :
    L.metricBound sort ≠ 0 :=
  ne_of_gt (L.metricBound_pos sort)

end Signature

end ContinuousLogic
