import ContinuousLogic.Signature

/-!
# Continuous prestructures and structures

An interpretation assigns a bounded pseudometric carrier to every sort and
interprets the symbols of the signature.  The prescribed symbol moduli are
measured against the sup distance on finite typed tuples.

A `Structure` is a separated `Prestructure`.  Keeping separation explicit is
important: metric reduced products naturally produce prestructures, and their
zero-distance quotients will be constructed generically in a later module.
-/

namespace ContinuousLogic

open scoped NNReal

universe u v w x

/-- A dependent assignment to a finite typed context. -/
abbrev Assignment {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x) {arity : ℕ} (Γ : Context L arity) :=
  (i : Fin arity) → Carrier (Γ i)

/-- The sup distance between two finite dependent tuples.  Its value on the
empty tuple is zero. -/
def tupleNNDist {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)] {arity : ℕ} {Γ : Context L arity}
    (a b : Assignment Carrier Γ) : ℝ≥0 :=
  Finset.univ.sup fun i ↦ nndist (a i) (b i)

/-- Every coordinate distance is bounded by the finite sup tuple distance. -/
theorem nndist_le_tupleNNDist {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)] {arity : ℕ}
    {Γ : Context L arity} (a b : Assignment Carrier Γ) (i : Fin arity) :
    nndist (a i) (b i) ≤ tupleNNDist Carrier a b :=
  Finset.le_sup (f := fun j : Fin arity ↦ nndist (a j) (b j))
    (Finset.mem_univ i)

@[simp]
theorem tupleNNDist_empty {L : Signature.{u, v, w}}
    (Carrier : L.SortType → Type x)
    [∀ sort, PseudoMetricSpace (Carrier sort)]
    (a b : Assignment Carrier (Context.empty L)) :
    tupleNNDist Carrier a b = 0 := by
  simp [tupleNNDist]

/-- A many-sorted bounded continuous prestructure.  No separation condition is
imposed on its pseudometric carriers. -/
structure Prestructure (L : Signature.{u, v, w}) where
  Carrier : L.SortType → Type x
  [carrierNonempty : ∀ sort, Nonempty (Carrier sort)]
  [carrierPseudoMetric : ∀ sort, PseudoMetricSpace (Carrier sort)]
  diameter_le : ∀ sort (x y : Carrier sort), nndist x y ≤ L.metricBound sort
  functionInterpretation : ∀ {arity domain codomain},
    L.Function (arity := arity) domain codomain →
      Assignment Carrier domain → Carrier codomain
  predicateInterpretation : ∀ {arity domain},
    L.Predicate (arity := arity) domain → Assignment Carrier domain → TruthValue
  function_control : ∀ {arity domain codomain}
      (symbol : L.Function (arity := arity) domain codomain) (a b),
    nndist (functionInterpretation symbol a) (functionInterpretation symbol b) ≤
      L.functionModulus symbol (tupleNNDist Carrier a b)
  predicate_control : ∀ {arity domain}
      (symbol : L.Predicate (arity := arity) domain) (a b),
    nndist (predicateInterpretation symbol a) (predicateInterpretation symbol b) ≤
      L.predicateModulus symbol (tupleNNDist Carrier a b)

namespace Prestructure

instance {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) : Nonempty (M.Carrier sort) :=
  M.carrierNonempty sort

instance {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) : PseudoMetricSpace (M.Carrier sort) :=
  M.carrierPseudoMetric sort

/-- The type of assignments into a prestructure. -/
abbrev Assignment (M : Prestructure.{u, v, w, x} L) {arity : ℕ}
    (Γ : Context L arity) := ContinuousLogic.Assignment M.Carrier Γ

/-- Sup distance on assignments into a prestructure. -/
def assignmentNNDist (M : Prestructure.{u, v, w, x} L) {arity : ℕ}
    {Γ : Context L arity} (a b : M.Assignment Γ) : ℝ≥0 :=
  tupleNNDist M.Carrier a b

@[simp]
theorem assignmentNNDist_eq_nndist (M : Prestructure.{u, v, w, x} L)
    {arity : ℕ} {Γ : Context L arity} (a b : M.Assignment Γ) :
    M.assignmentNNDist a b = nndist a b :=
  rfl

theorem function_control' (M : Prestructure.{u, v, w, x} L)
    {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) (a b) :
    nndist (M.functionInterpretation symbol a) (M.functionInterpretation symbol b) ≤
      L.functionModulus symbol (M.assignmentNNDist a b) :=
  M.function_control symbol a b

theorem predicate_control' (M : Prestructure.{u, v, w, x} L)
    {arity domain} (symbol : L.Predicate (arity := arity) domain) (a b) :
    nndist (M.predicateInterpretation symbol a) (M.predicateInterpretation symbol b) ≤
      L.predicateModulus symbol (M.assignmentNNDist a b) :=
  M.predicate_control symbol a b

/-- A function-symbol interpretation satisfies the signature's control in the
ordinary `DistanceControl.Controls` interface. -/
theorem function_controls (M : Prestructure.{u, v, w, x} L)
    {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) :
    (L.functionModulus symbol).Controls (M.functionInterpretation symbol) := by
  intro a b
  exact M.function_control symbol a b

/-- A predicate-symbol interpretation satisfies the signature's control in
the ordinary `DistanceControl.Controls` interface. -/
theorem predicate_controls (M : Prestructure.{u, v, w, x} L)
    {arity domain} (symbol : L.Predicate (arity := arity) domain) :
    (L.predicateModulus symbol).Controls (M.predicateInterpretation symbol) := by
  intro a b
  exact M.predicate_control symbol a b

end Prestructure

/-- A continuous structure is a prestructure whose pseudometric carriers are
separated. -/
structure Structure (L : Signature.{u, v, w}) extends Prestructure.{u, v, w, x} L where
  eq_of_nndist_eq_zero : ∀ {sort} {x y : Carrier sort}, nndist x y = 0 → x = y

namespace Structure

theorem eq_of_nndist_eq_zero' (M : Structure.{u, v, w, x} L)
    {sort} {x y : M.Carrier sort} (h : nndist x y = 0) : x = y :=
  M.eq_of_nndist_eq_zero h

end Structure

end ContinuousLogic
