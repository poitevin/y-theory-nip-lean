import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.DeriveEncodable
import ContinuousLogic.Syntax.Formula

/-!
# Countable rational connective codes

The unrestricted semantic connective layer is intentionally large.  This file
defines a countable family of rational piecewise-affine lattice expressions on
each finite truth-value cube.  `ConnectiveDensity` proves that their bounded
interpretations uniformly approximate every semantic connective.
-/

namespace ContinuousLogic

open scoped Topology

/-- Clamp a real number to the truth-value interval `[0,1]`. -/
def clampTruthValue (x : ℝ) : TruthValue :=
  ⟨max 0 (min 1 x),
    le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

@[simp]
theorem clampTruthValue_coe (x : ℝ) :
    (clampTruthValue x : ℝ) = max 0 (min 1 x) :=
  rfl

/-- Clamping to the truth-value interval is continuous. -/
theorem continuous_clampTruthValue : Continuous clampTruthValue := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

@[simp]
theorem clampTruthValue_eq_trueValue_iff (value : ℝ) :
    clampTruthValue value = trueValue ↔ value ≤ 0 := by
  rw [Subtype.ext_iff]
  simp [clampTruthValue_coe]

theorem coe_clampTruthValue_pos_iff (value : ℝ) :
    0 < (clampTruthValue value : ℝ) ↔ 0 < value := by
  simp [clampTruthValue_coe]

/-- A finite rational lattice expression on an `arity`-dimensional
truth-value cube. -/
inductive RationalLatticeCode (arity : ℕ) where
  | constant : ℚ → RationalLatticeCode arity
  | affine : Fin arity → ℚ → ℚ → RationalLatticeCode arity
  | min : RationalLatticeCode arity → RationalLatticeCode arity →
      RationalLatticeCode arity
  | max : RationalLatticeCode arity → RationalLatticeCode arity →
      RationalLatticeCode arity
  deriving Encodable

namespace RationalLatticeCode

/-- The unbounded real-valued piecewise-affine interpretation of a rational
lattice code. -/
def realValue {arity : ℕ} :
    RationalLatticeCode arity → (Fin arity → TruthValue) → ℝ
  | .constant value, _ => value
  | .affine coordinate bias slope, values =>
      (bias : ℝ) + (slope : ℝ) * (values coordinate : ℝ)
  | .min left right, values =>
      Min.min (left.realValue values) (right.realValue values)
  | .max left right, values =>
      Max.max (left.realValue values) (right.realValue values)

/-- Every rational lattice code denotes a continuous real-valued function. -/
theorem continuous_realValue {arity : ℕ}
    (code : RationalLatticeCode arity) : Continuous code.realValue := by
  induction code with
  | constant value => exact continuous_const
  | affine coordinate bias slope =>
      exact continuous_const.add
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply coordinate)))
  | min left right leftContinuous rightContinuous =>
      exact leftContinuous.min rightContinuous
  | max left right leftContinuous rightContinuous =>
      exact leftContinuous.max rightContinuous

/-- The bundled continuous real interpretation of a rational lattice code. -/
def realContinuousMap {arity : ℕ} (code : RationalLatticeCode arity) :
    C((Fin arity → TruthValue), ℝ) :=
  ⟨code.realValue, code.continuous_realValue⟩

/-- The bounded interpretation obtained by clamping the final piecewise-affine
value. -/
def boundedValue {arity : ℕ} (code : RationalLatticeCode arity)
    (values : Fin arity → TruthValue) : TruthValue :=
  clampTruthValue (code.realValue values)

/-- A rational lattice code determines a controlled semantic connective. -/
noncomputable def toConnective {arity : ℕ}
    (code : RationalLatticeCode arity) : Connective arity :=
  Connective.ofContinuous code.boundedValue
    (continuous_clampTruthValue.comp code.continuous_realValue)

@[simp]
theorem toConnective_apply {arity : ℕ} (code : RationalLatticeCode arity)
    (values : Fin arity → TruthValue) :
    code.toConnective values = code.boundedValue values :=
  rfl

/-- Rational lattice codes are countable in every fixed arity. -/
instance (arity : ℕ) : Countable (RationalLatticeCode arity) :=
  Encodable.countable

end RationalLatticeCode

/-- Formulas whose truth constants and semantic connective nodes are coded by
rational data.  Atomic terms and symbols remain those of the ambient
signature; countability of the whole fragment is therefore stated later under
the appropriate countability assumptions on the signature. -/
inductive RationalFormula (L : Signature.{u, v, w}) :
    {arity : ℕ} → Context L arity → Type (max u v w)
  | distance {arity : ℕ} {Γ : Context L arity} {sort}
      (left right : Term L Γ sort) : RationalFormula L Γ
  | predicate {arity : ℕ} {Γ : Context L arity} {symbolArity : ℕ} {domain}
      (symbol : L.Predicate (arity := symbolArity) domain)
      (arguments : ∀ i, Term L Γ (domain i)) : RationalFormula L Γ
  | constant {arity : ℕ} {Γ : Context L arity}
      (value : ℚ) : RationalFormula L Γ
  | connective {arity : ℕ} {Γ : Context L arity} {connectiveArity : ℕ}
      (code : RationalLatticeCode connectiveArity)
      (children : Fin connectiveArity → RationalFormula L Γ) :
      RationalFormula L Γ
  | iSup {arity : ℕ} {Γ : Context L arity} (sort : L.SortType) :
      RationalFormula L (Context.cons sort Γ) → RationalFormula L Γ
  | iInf {arity : ℕ} {Γ : Context L arity} (sort : L.SortType) :
      RationalFormula L (Context.cons sort Γ) → RationalFormula L Γ

namespace RationalFormula

/-- Interpret a rational formula in the unrestricted semantic syntax. -/
@[simp]
noncomputable def toFormula {L : Signature.{u, v, w}} {arity : ℕ}
    {Γ : Context L arity} : RationalFormula L Γ → Formula L Γ
  | .distance left right => .distance left right
  | .predicate symbol arguments => .predicate symbol arguments
  | .constant value => .constant (clampTruthValue value)
  | .connective code children =>
      .connective code.toConnective (fun i ↦ (children i).toFormula)
  | .iSup sort body => .iSup sort body.toFormula
  | .iInf sort body => .iInf sort body.toFormula

end RationalFormula

end ContinuousLogic
