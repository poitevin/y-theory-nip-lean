import YTheoryNIP.AuxiliaryBallRestriction

/-! Interpretation of Banach terms and atomic metric formulas. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula
open scoped NNReal

noncomputable section

universe u

variable {I H : Type u} [Nonempty I] [LT I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev banachLanguage := IntrinsicFormula.language

abbrev banachStructure (A : Axes I H) : Structure.{0,0,0,u} banachLanguage :=
  standardRationalBanachBallStructure (E := Interpreted A)

def banachAssignment {n : ℕ} {Γ : Context banachLanguage n}
    (A : Axes I H) (a : (banachStructure A).Assignment Γ) :
    (standard A).Assignment (HContext Γ) :=
  fun i => (ballEquiv A (Γ i) (a i)).val

/-- The underlying Hilbert operations interpret all Banach terms. -/
def liftTerm {n : ℕ} {Γ : Context banachLanguage n} {r : ℚ≥0} :
    Term banachLanguage Γ r → HTerm (HContext Γ) r
  | .variable (.ofIndex i) => .variable (.ofIndex i)
  | .func f ts => .func (.hilbert f) (fun i => liftTerm (ts i))

theorem liftTerm_eval {n : ℕ} {Γ : Context banachLanguage n}
    (A : Axes I H) (a : (banachStructure A).Assignment Γ) :
    ∀ {r : ℚ≥0} (t : Term banachLanguage Γ r),
      (liftTerm t |>.realize (standard A).toPrestructure (banachAssignment A a) :
        RationalNormBall H r).val = (t.realize (banachStructure A).toPrestructure a :
          RationalNormBall (Interpreted A) r).val.val
  | _, .variable (.ofIndex _) => rfl
  | _, .func (symbolArity := k) f args => by
    have ih (i : Fin k) := liftTerm_eval A a (args i)
    cases f with
    | inclusion h => exact ih 0
    | zero r => rfl
    | neg r => exact congrArg Neg.neg (ih 0)
    | add r s => exact congrArg₂ (· + ·) (ih 0) (ih 1)
    | smul c r => exact congrArg ((c : ℝ) • ·) (ih 0)
termination_by structural _ t => t

private def distanceGate (R : ℚ≥0) : Connective 1 :=
  Connective.ofContinuous
    (fun v => IntrinsicFormula.encode
      (normScale (R+R) * (v 0 : ℝ) / IntrinsicFormula.boundary R))
    (by apply IntrinsicFormula.continuous_encode.comp; fun_prop)

/-- A Banach metric atom is the augmented norm of a difference, normalized
by the metric bound of the original Banach sort. -/
def distanceFormula {n : ℕ} {Γ : Context banachLanguage n} {R : ℚ≥0}
    (x y : Term banachLanguage Γ R) : Formula language (HContext Γ) :=
  .connective (distanceGate R)
    (fun _ => liftUnary (normFormula (R+R)) (hsub (liftTerm x) (liftTerm y)))

theorem distanceFormula_eval {n : ℕ} {Γ : Context banachLanguage n} {R : ℚ≥0}
    (A : Axes I H) (x y : Term banachLanguage Γ R) (a : (banachStructure A).Assignment Γ) :
    (distanceFormula x y).realize (standard A).toPrestructure (banachAssignment A a) =
      (Formula.distance x y).realize (banachStructure A).toPrestructure a := by
  apply Subtype.ext
  rw [distanceFormula,Formula.realize.eq_def]
  change (IntrinsicFormula.encode (normScale (R+R) *
    ((liftUnary (normFormula (R+R)) (hsub (liftTerm x) (liftTerm y))).realize
      (standard A).toPrestructure (banachAssignment A a) : ℝ) / IntrinsicFormula.boundary R) : ℝ) = _
  rw [realize_liftUnary,normFormula_eval,mul_div_cancel₀ _ (normScale_pos _).ne']
  simp only [hsub,realize_hadd_val,realize_hneg_val,liftTerm_eval,← sub_eq_add_neg]
  let x' := x.realize (banachStructure A).toPrestructure a
  let y' := y.realize (banachStructure A).toPrestructure a
  have h (v w : RationalNormBall (Interpreted A) R) :
      ((normalizedDistance (banachStructure A).toPrestructure R v w : TruthValue) : ℝ) =
        augmentedNorm (q A) (v.val.val - w.val.val) / IntrinsicFormula.boundary R := by
    rw [normalizedDistance_coe,NNReal.coe_div,coe_nndist]
    change dist v.val w.val / IntrinsicFormula.boundary R = _
    rw [dist_eq_norm]
    rfl
  change (IntrinsicFormula.encode
    (augmentedNorm (q A) (x'.val.val-y'.val.val) / IntrinsicFormula.boundary R) : ℝ) =
    (normalizedDistance (banachStructure A).toPrestructure R x' y' : ℝ)
  rw [← h]
  exact congrArg Subtype.val (show IntrinsicFormula.encode
    (normalizedDistance (banachStructure A).toPrestructure R x' y' : ℝ) = _ from by
      apply Subtype.ext
      rw [show (IntrinsicFormula.encode _ : ℝ) = min 1 (max 0 _) from rfl,
        max_eq_right (normalizedDistance _ _ _ _).property.1,
        min_eq_right (normalizedDistance _ _ _ _).property.2])

end
end YTheoryNIP.AuxiliaryLanguage
