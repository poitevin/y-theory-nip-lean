import ContinuousLogic.Examples.BanachBalls
import ContinuousLogic.Theory
import ContinuousLogic.Syntax.FiniteQuantification
import NormFormula.Analytic.YSpace

/-! The parameter-free syntax for the second difference on rational Banach balls. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples
open scoped NNReal

noncomputable section

abbrev language : Signature.{0, 0, 0} := rationalBanachBallSignature

abbrev BallTerm {n : ℕ} (Γ : Context language n) (r : ℚ≥0) := Term language Γ r

private def zeroTerm {n : ℕ} {Γ : Context language n} (r : ℚ≥0) : BallTerm Γ r :=
  .func (.zero r) (fun i => i.elim0)

def addTerm {n : ℕ} {Γ : Context language n} {r s : ℚ≥0}
    (x : BallTerm Γ r) (y : BallTerm Γ s) : BallTerm Γ (r + s) :=
  .func (.add r s) (Fin.cons x (Fin.cons y (fun i => i.elim0)))

def negTerm {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (x : BallTerm Γ r) : BallTerm Γ r :=
  .func (.neg r) (fun _ => x)

def inclusionTerm {n : ℕ} {Γ : Context language n} {r s : ℚ≥0}
    (h : r ≤ s) (x : BallTerm Γ r) : BallTerm Γ s :=
  .func (.inclusion h) (fun _ => x)

def smulTerm {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (a : ℚ) (x : BallTerm Γ r) : BallTerm Γ (a.nnabs * r) :=
  .func (.smul a r) (fun _ => x)

private def normAtom {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (x : BallTerm Γ r) : Formula language Γ :=
  .distance x (zeroTerm r)

/-- Normalized distance to zero is the Banach norm atom of the pure language. -/
def banachNormFormula (R : ℚ≥0) : Formula language (fun _ : Fin 1 => R) :=
  normAtom (.variable (.ofIndex 0))

/-- The rational scalar in (12). -/
def step (R : ℚ≥0) : ℚ := 1 / (4 * (R : ℚ))

def encode (a : ℝ) : TruthValue :=
  ⟨min 1 (max 0 a), le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem encode_eq_trueValue_iff (a : ℝ) : encode a = trueValue ↔ a ≤ 0 := by
  constructor
  · intro h
    have h' : min 1 (max 0 a) = 0 := congrArg Subtype.val h
    by_contra ha
    exact (ne_of_gt (lt_min zero_lt_one ((lt_of_not_ge ha).trans_le (le_max_right _ _)))) h'
  · intro h
    apply Subtype.ext
    change min 1 (max 0 a) = 0
    rw [max_eq_left h, min_eq_right zero_le_one]

theorem continuous_encode : Continuous encode := by
  apply Continuous.subtype_mk
  exact continuous_const.min (continuous_const.max continuous_id)

/-- An expression in finitely many formula values, clamped into the unit interval. -/
def composeClamped {n k : ℕ} {Γ : Context language n}
    (f : (Fin k → TruthValue) → ℝ) (hf : Continuous f)
    (φ : Fin k → Formula language Γ) : Formula language Γ :=
  .connective (Connective.ofContinuous (encode ∘ f) (continuous_encode.comp hf)) φ

theorem eval_composeClamped {n k : ℕ} {Γ : Context language n}
    (f : (Fin k → TruthValue) → ℝ) (hf : Continuous f)
    (φ : Fin k → Formula language Γ) (M : Prestructure language) (a : M.Assignment Γ) :
    (composeClamped f hf φ).realize M a = encode (f (fun i => (φ i).realize M a)) := rfl


def boundary (r : ℚ≥0) : ℝ := (rationalBallMetricBound r : ℝ)

private def secondGate (r : ℚ≥0) : Connective 3 :=
  Connective.ofContinuous
    (fun v => encode (((boundary r * (v 0 : ℝ)) ^ 2 + (boundary r * (v 1 : ℝ)) ^ 2 -
      2 * (boundary 3 * (v 2 : ℝ)) ^ 2) / 32))
    (by apply continuous_encode.comp; unfold boundary; fun_prop)

private def bodyContext (R : ℚ≥0) : Context language 2 :=
  Context.cons (3 : ℚ≥0) ((fun _ : Fin 1 => R))

private def secondBody (R : ℚ≥0) : Formula language (bodyContext R) :=
  let z : BallTerm (bodyContext R) 3 := .variable (.ofIndex 0)
  let x : BallTerm (bodyContext R) R := .variable (.ofIndex 1)
  let tx := smulTerm (step R) x
  .connective (secondGate (3 + (step R).nnabs * R))
    ![normAtom (addTerm z tx), normAtom (addTerm z (negTerm tx)), normAtom z]

/-- The infimum predicate of (12), with the numerator divided by 32 and
clamped into the unit interval. Its only free variable is of sort `B_R`. -/
def hilbertSquareFormula (R : ℚ≥0) : Formula language ((fun _ : Fin 1 => R)) :=
  .iInf (3 : ℚ≥0) (secondBody R)

private def unarySubstitution {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (x : BallTerm Γ r) : Term.Substitution (fun _ : Fin 1 => r) Γ
  | _, .ofIndex _ => x

/-- Interpret any one-variable formula at a term in an extended context. -/
def applyUnary {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (φ : Formula language (fun _ : Fin 1 => r)) (x : BallTerm Γ r) :
    Formula language Γ :=
  φ.substitute (unarySubstitution x)

theorem eval_applyUnary {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (φ : Formula language (fun _ : Fin 1 => r)) (x : BallTerm Γ r)
    (M : Prestructure language) (a : M.Assignment Γ) :
    (applyUnary φ x).realize M a = φ.realize M (fun _ => x.realize M a) := by
  rw [applyUnary, Formula.realize_substitute]
  rfl

/-- The pure rational Banach-ball structure of the paper's concrete `Y`. -/
abbrev concreteY : Prestructure.{0, 0, 0, 0} language :=
  (standardRationalBanachBallStructure (E := NormFormula.HalfGraph.Y)).toPrestructure

/-- The complete closed-condition theory in the pure rational Banach-ball language. -/
def theoryY : Theory language := Theory.completeTheory concreteY

theorem sentenceValue_eq_of_models (M : Prestructure language)
    (hM : Theory.Models theoryY M) (φ : Formula.Sentence language) :
    φ.sentenceValue concreteY = φ.sentenceValue M :=
  Theory.elementarilyEquivalent_of_models_completeTheory concreteY M hM φ

/-- Encode a universal zero condition as an infimum of its complement. -/
private def complementGate : Connective 1 :=
  Connective.ofContinuous
    (fun v => ⟨1 - (v 0 : ℝ), sub_nonneg.mpr (v 0).property.2,
      sub_le_self _ (v 0).property.1⟩)
    (by apply Continuous.subtype_mk; fun_prop)

def complement {n : ℕ} {Γ : Context language n} (φ : Formula language Γ) :
    Formula language Γ :=
  .connective complementGate (fun _ => φ)

theorem eval_complement {n : ℕ} {Γ : Context language n} (φ : Formula language Γ)
    (M : Prestructure language) (a : M.Assignment Γ) :
    ((complement φ).realize M a : ℝ) = 1 - (φ.realize M a : ℝ) := rfl

/-- A zero identity on a finite tuple of bounded sorts transfers to all
models of the complete pure rational Banach-ball theory of `Y`. -/
theorem transfer_zero {n : ℕ} {Γ : Context language n}
    (M : Prestructure language) (hM : Theory.Models theoryY M)
    (φ : Formula language Γ) (hφ : ∀ a, φ.realize concreteY a = trueValue)
    (a : M.Assignment Γ) : φ.realize M a = trueValue := by
  let ψ := complement φ
  have hψ : (ψ.iInfAll Γ).sentenceValue concreteY = falseValue := by
    apply Subtype.ext
    apply le_antisymm (ψ.iInfAll Γ |>.sentenceValue concreteY).property.2
    change 1 ≤ ((ψ.iInfAll Γ).sentenceValue concreteY : ℝ)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b, hb⟩ := ψ.exists_realize_lt_iInfAll_add Γ concreteY ε hε
    change ((complement φ).realize concreteY b : ℝ) < _ at hb
    rw [eval_complement, hφ b, trueValue_coe, sub_zero] at hb
    exact hb.le
  have hMψ := (sentenceValue_eq_of_models M hM (ψ.iInfAll Γ)).symm.trans hψ
  have h := ψ.iInfAll_sentenceValue_le Γ M a
  rw [hMψ] at h
  have hreal : (1 : ℝ) ≤ ((complement φ).realize M a : ℝ) := h
  rw [eval_complement] at hreal
  apply Subtype.ext
  simp only [trueValue_coe]
  linarith [(φ.realize M a).property.1]

section Evaluate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev standard := (standardRationalBanachBallStructure (E := E)).toPrestructure

private theorem eval_normAtom {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (x : BallTerm Γ r) (a : (standard (E := E)).Assignment Γ) :
    ((normAtom x).realize (standard (E := E)) a : ℝ) =
      ‖(show RationalNormBall E r from x.realize (standard (E := E)) a).val‖ / boundary r := by
  rw [normAtom, Formula.realize.eq_def, normalizedDistance_coe, NNReal.coe_div, coe_nndist]
  change dist (show RationalNormBall E r from x.realize (standard (E := E)) a).val (0 : E) /
    boundary r = _
  rw [dist_zero_right]

theorem boundary_pos (r : ℚ≥0) : 0 < boundary r := by
  unfold boundary
  exact_mod_cast rationalBallMetricBound_pos r

theorem eval_banachNormFormula (R : ℚ≥0) (x : RationalNormBall E R) :
    ((banachNormFormula R).realize (standard (E := E)) (fun _ => x) : ℝ) =
      ‖x.val‖ / boundary R :=
  eval_normAtom (.variable (.ofIndex 0)) (fun _ => x)

private theorem eval_secondBody (R : ℚ≥0) (x : RationalNormBall E R) (z : RationalNormBall E 3) :
    (secondBody R).realize (standard (E := E)) (Fin.cons z (fun _ => x)) =
      encode ((‖z.val + ((step R : ℚ) : ℝ) • x.val‖ ^ 2 +
        ‖z.val - ((step R : ℚ) : ℝ) • x.val‖ ^ 2 - 2 * ‖z.val‖ ^ 2) / 32) := by
  simp only [secondBody, Formula.realize, secondGate, Connective.ofContinuous_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, eval_normAtom,
    mul_div_cancel₀ _ (boundary_pos _).ne']
  simp only [sub_eq_add_neg]
  rfl

/-- On actual closed rational balls the formula evaluates to the infimum of
the normalized, clipped symmetric differences. -/
theorem eval_hilbertSquareFormula (R : ℚ≥0) (x : RationalNormBall E R) :
    ((hilbertSquareFormula R).realize (standard (E := E)) (fun _ => x) : ℝ) =
      ⨅ z : RationalNormBall E 3,
        min 1 (max 0 ((‖z.val + ((step R : ℚ) : ℝ) • x.val‖ ^ 2 +
          ‖z.val - ((step R : ℚ) : ℝ) • x.val‖ ^ 2 - 2 * ‖z.val‖ ^ 2) / 32)) := by
  rw [hilbertSquareFormula, Formula.realize.eq_def]
  letI : Nonempty (RationalNormBall E 3) := ⟨rationalBallZero 3⟩
  rw [Set.Icc.coe_iInf zero_le_one]
  congr 1
  funext z
  exact congrArg Subtype.val (eval_secondBody R x z)

end Evaluate

end
end YTheoryNIP.IntrinsicFormula
