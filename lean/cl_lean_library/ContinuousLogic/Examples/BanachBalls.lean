import ContinuousLogic.Structure
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Rational Banach-ball acceptance structure

This file exercises the generic kernel on the standard many-sorted language
for Banach spaces.  Sorts are nonnegative rational radii.  The language has
coherent inclusions, zero in every ball, negation, addition, and rational
scalar multiplication.  A real normed space supplies the intended structure
on its closed rational balls.

The definitions are an independent generic-kernel adapter informed by the
proved `RationalBallSystem` and `BallTerm` development in `norm_formula`; this
module does not import that application-specific namespace.
-/

namespace ContinuousLogic.Examples

open scoped NNReal

/-- A positive metric bound for the ball of radius `r`, including `r = 0`. -/
def rationalBallMetricBound (r : ℚ≥0) : ℝ≥0 :=
  max 1 (2 * (r : ℝ≥0))

theorem rationalBallMetricBound_pos (r : ℚ≥0) :
    0 < rationalBallMetricBound r :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Function symbols of the rational Banach-ball language. -/
inductive RationalBallFunction :
    {arity : ℕ} → (Fin arity → ℚ≥0) → ℚ≥0 → Type
  | inclusion {r s : ℚ≥0} (h : r ≤ s) :
      RationalBallFunction (fun _ : Fin 1 ↦ r) s
  | zero (r : ℚ≥0) :
      RationalBallFunction (fun i : Fin 0 ↦ Fin.elim0 i) r
  | neg (r : ℚ≥0) :
      RationalBallFunction (fun _ : Fin 1 ↦ r) r
  | add (r s : ℚ≥0) :
      RationalBallFunction ![r, s] (r + s)
  | smul (q : ℚ) (r : ℚ≥0) :
      RationalBallFunction (fun _ : Fin 1 ↦ r) (q.nnabs * r)

/-- The predicate-free rational Banach-ball signature.  Predicates can later
be added by an ordinary signature expansion. -/
def rationalBanachBallSignature : Signature where
  SortType := ℚ≥0
  Function := RationalBallFunction
  Predicate := fun _ ↦ PEmpty
  metricBound := rationalBallMetricBound
  metricBound_pos := rationalBallMetricBound_pos
  functionModulus := fun symbol ↦ by
    cases symbol with
    | inclusion => exact DistanceControl.id
    | zero => exact DistanceControl.zero
    | neg => exact DistanceControl.id
    | add => exact DistanceControl.lipschitz 2
    | smul q _ => exact DistanceControl.lipschitz (q.nnabs : ℝ≥0)
  predicateModulus := nofun
  functionModulus_continuous := fun symbol ↦ by
    cases symbol with
    | inclusion => exact DistanceControl.continuous_id
    | zero => exact DistanceControl.continuous_zero
    | neg => exact DistanceControl.continuous_id
    | add => exact DistanceControl.continuous_lipschitz 2
    | smul q _ => exact DistanceControl.continuous_lipschitz (q.nnabs : ℝ≥0)
  predicateModulus_continuous := nofun

/-- The closed ball of rational radius `r` in a real normed space. -/
abbrev RationalNormBall (E : Type*) [Norm E] (r : ℚ≥0) :=
  {x : E // ‖x‖ ≤ (r : ℝ)}

variable {E : Type*} [NormedAddCommGroup E]

/-- Inclusion between nested rational balls. -/
def rationalBallInclusion {r s : ℚ≥0} (h : r ≤ s) :
    RationalNormBall E r → RationalNormBall E s :=
  fun x ↦ ⟨x, x.2.trans (by exact_mod_cast h)⟩

/-- Zero as an element of every rational ball. -/
def rationalBallZero (r : ℚ≥0) : RationalNormBall E r :=
  ⟨0, by simpa using (show (0 : ℝ) ≤ r by positivity)⟩

/-- Negation on a rational ball. -/
def rationalBallNeg (r : ℚ≥0) :
    RationalNormBall E r → RationalNormBall E r :=
  fun x ↦ ⟨-x, by simpa using x.2⟩

/-- The actual addition interpretation on dependent two-tuples. -/
def rationalBallAddTuple (r s : ℚ≥0)
    (a : Assignment (RationalNormBall E) (![r, s] :
      Context rationalBanachBallSignature 2)) : RationalNormBall E (r + s) :=
  ⟨a 0 + a 1, by
    calc
      ‖(a 0 : E) + (a 1 : E)‖ ≤ ‖(a 0 : E)‖ + ‖(a 1 : E)‖ := norm_add_le _ _
      _ ≤ (r : ℝ) + (s : ℝ) := add_le_add (a 0).2 (a 1).2
      _ = ((r + s : ℚ≥0) : ℝ) := by norm_cast⟩

/-- Rational scalar multiplication between its prescribed ball sorts. -/
def rationalBallSmul [NormedSpace ℝ E] (q : ℚ) (r : ℚ≥0) :
    RationalNormBall E r → RationalNormBall E (q.nnabs * r) :=
  fun x ↦ ⟨(q : ℝ) • x.1, by
    rw [norm_smul, Real.norm_eq_abs]
    have hq : |(q : ℝ)| = ((q.nnabs : ℚ≥0) : ℝ) := by norm_cast
    rw [hq]
    calc
      ((q.nnabs : ℚ≥0) : ℝ) * ‖x.1‖ ≤
          ((q.nnabs : ℚ≥0) : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left x.2 (by positivity)
      _ = ((q.nnabs * r : ℚ≥0) : ℝ) := by norm_cast⟩

/-- Every real normed space interprets the rational Banach-ball signature on
its closed rational balls. -/
noncomputable def standardRationalBanachBallStructure [NormedSpace ℝ E] :
    Structure rationalBanachBallSignature where
  Carrier := RationalNormBall E
  carrierNonempty := fun r ↦ ⟨rationalBallZero (E := E) r⟩
  carrierPseudoMetric := fun _ ↦ inferInstance
  diameter_le := by
    intro r x y
    change ℚ≥0 at r
    rw [← NNReal.coe_le_coe]
    change dist (x : E) (y : E) ≤ max 1 (2 * (r : ℝ))
    rw [dist_eq_norm]
    calc
      ‖(x : E) - (y : E)‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
      _ ≤ (r : ℝ) + (r : ℝ) := add_le_add x.2 y.2
      _ = 2 * (r : ℝ) := by ring
      _ ≤ max 1 (2 * (r : ℝ)) := le_max_right _ _
  functionInterpretation := by
    intro arity domain codomain symbol
    cases symbol with
    | inclusion h => exact fun a ↦ rationalBallInclusion h (a 0)
    | zero => exact fun _ ↦ rationalBallZero codomain
    | neg => exact fun a ↦ rationalBallNeg codomain (a 0)
    | add r s => exact rationalBallAddTuple r s
    | smul q r => exact fun a ↦ rationalBallSmul q r (a 0)
  predicateInterpretation := nofun
  function_control := by
    intro arity domain codomain symbol a b
    cases symbol with
    | inclusion h =>
        simpa [rationalBanachBallSignature, rationalBallInclusion,
          DistanceControl.id] using
            (nndist_le_tupleNNDist (L := rationalBanachBallSignature)
              (RationalNormBall E) a b 0)
    | zero =>
        change nndist (rationalBallZero codomain)
          (rationalBallZero codomain) ≤ 0
        simp
    | neg =>
        rw [← NNReal.coe_le_coe]
        change dist (-(a 0 : RationalNormBall E codomain) : E)
            (-(b 0 : RationalNormBall E codomain) : E) ≤
          (tupleNNDist (L := rationalBanachBallSignature)
            (RationalNormBall E) a b : ℝ)
        rw [dist_neg_neg]
        exact_mod_cast
          nndist_le_tupleNNDist (L := rationalBanachBallSignature)
            (RationalNormBall E) a b 0
    | add r s =>
        rw [← NNReal.coe_le_coe]
        change dist (((a 0 : RationalNormBall E r) : E) +
            ((a 1 : RationalNormBall E s) : E))
            (((b 0 : RationalNormBall E r) : E) +
            ((b 1 : RationalNormBall E s) : E)) ≤
          2 * (tupleNNDist (L := rationalBanachBallSignature)
            (RationalNormBall E) a b : ℝ)
        calc
          dist (((a 0 : RationalNormBall E r) : E) +
              ((a 1 : RationalNormBall E s) : E))
              (((b 0 : RationalNormBall E r) : E) +
              ((b 1 : RationalNormBall E s) : E)) ≤
              dist (a 0 : RationalNormBall E r)
                  (b 0 : RationalNormBall E r) +
                dist (a 1 : RationalNormBall E s)
                  (b 1 : RationalNormBall E s) := dist_add_add_le _ _ _ _
          _ ≤ (tupleNNDist (L := rationalBanachBallSignature)
                (RationalNormBall E) a b : ℝ) +
              (tupleNNDist (L := rationalBanachBallSignature)
                (RationalNormBall E) a b : ℝ) := by
            gcongr
            · exact_mod_cast
                nndist_le_tupleNNDist (L := rationalBanachBallSignature)
                  (RationalNormBall E) a b 0
            · exact_mod_cast
                nndist_le_tupleNNDist (L := rationalBanachBallSignature)
                  (RationalNormBall E) a b 1
          _ = 2 * (tupleNNDist (L := rationalBanachBallSignature)
              (RationalNormBall E) a b : ℝ) := by ring
    | smul q r =>
        have hcoordinate :=
          nndist_le_tupleNNDist (L := rationalBanachBallSignature)
            (RationalNormBall E) a b 0
        have hq : ‖(q : ℝ)‖ = ((q.nnabs : ℚ≥0) : ℝ) := by
          rw [Real.norm_eq_abs]
          norm_cast
        rw [← NNReal.coe_le_coe]
        change dist ((q : ℝ) • ((a 0 : RationalNormBall E r) : E))
            ((q : ℝ) • ((b 0 : RationalNormBall E r) : E)) ≤
          ((q.nnabs : ℚ≥0) : ℝ) *
            (tupleNNDist (L := rationalBanachBallSignature)
              (RationalNormBall E) a b : ℝ)
        rw [dist_smul₀, hq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcoordinate)
          (by positivity)
  predicate_control := nofun
  eq_of_nndist_eq_zero := by
    intro r x y h
    exact nndist_eq_zero.mp h

def rationalBallZeroSymbol (r : ℚ≥0) :
    rationalBanachBallSignature.Constant r :=
  RationalBallFunction.zero r

def rationalBallAddSymbol (r s : ℚ≥0) :
    rationalBanachBallSignature.Function ![r, s] (r + s) :=
  RationalBallFunction.add r s

example [NormedSpace ℝ E] (r : ℚ≥0) :
    Nonempty ((standardRationalBanachBallStructure (E := E)).Carrier r) :=
  inferInstance

end ContinuousLogic.Examples
