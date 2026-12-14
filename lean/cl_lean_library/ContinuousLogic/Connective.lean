import ContinuousLogic.TruthValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Explicitly controlled semantic connectives

The general semantic layer permits arbitrary finitary maps on truth values
once they carry a proved direct distance control.  The compact-cube constructor
below packages every continuous map in this form.  Keeping the control explicit
lets formula continuity be structural and assumption-free.
-/

namespace ContinuousLogic

/-- A finitary truth-value connective with an explicit uniform-continuity
control. -/
structure Connective (arity : ℕ) where
  toFun : (Fin arity → TruthValue) → TruthValue
  modulus : DistanceControl
  control : modulus.Controls toFun

namespace Connective

instance {arity : ℕ} : CoeFun (Connective arity)
    (fun _ ↦ (Fin arity → TruthValue) → TruthValue) :=
  ⟨Connective.toFun⟩

/-- A constant connective of any arity. -/
def constant {arity : ℕ} (value : TruthValue) : Connective arity where
  toFun := fun _ ↦ value
  modulus := DistanceControl.zero
  control := DistanceControl.zero_controls_const value

/-- Projection to one input coordinate. -/
def projection {arity : ℕ} (i : Fin arity) : Connective arity where
  toFun := fun values ↦ values i
  modulus := DistanceControl.id
  control := by
    intro values₁ values₂
    exact nndist_le_pi_nndist values₁ values₂ i

@[simp]
theorem constant_apply {arity : ℕ} (value : TruthValue)
    (values : Fin arity → TruthValue) : constant value values = value :=
  rfl

@[simp]
theorem projection_apply {arity : ℕ} (i : Fin arity)
    (values : Fin arity → TruthValue) : projection i values = values i :=
  rfl

theorem uniformContinuous {arity : ℕ} (connective : Connective arity) :
    UniformContinuous connective :=
  connective.control.uniformContinuous

/-- Every positive output error admits one positive coordinatewise input
tolerance for a finitary connective. -/
theorem exists_coordinatewise_tolerance {arity : ℕ}
    (connective : Connective arity) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ first second : Fin arity → TruthValue,
      (∀ coordinate,
        |(first coordinate : ℝ) - (second coordinate : ℝ)| < δ) →
      |(connective first : ℝ) - (connective second : ℝ)| < ε := by
  obtain ⟨δ, hδ, hmodulus⟩ :=
    Metric.uniformContinuous_iff.mp connective.uniformContinuous ε hε
  refine ⟨δ, hδ, fun first second hcoordinates => ?_⟩
  have hdist : dist first second < δ := by
    rw [dist_pi_lt_iff hδ]
    intro coordinate
    simpa [Real.dist_eq] using hcoordinates coordinate
  simpa [Real.dist_eq] using hmodulus hdist

/-- Every continuous finitary truth-value map has a canonical direct control,
because its finite truth-value cube is compact. -/
noncomputable def ofContinuous {arity : ℕ}
    (f : (Fin arity → TruthValue) → TruthValue) (hf : Continuous f) :
    Connective arity := by
  let huniform : UniformContinuous f :=
    CompactSpace.uniformContinuous_of_continuous hf
  exact
    { toFun := f
      modulus := DistanceControl.ofUniformContinuousBounded f 1
        (fun x y ↦ truthValue_nndist_le_one (f x) (f y)) huniform
      control := DistanceControl.ofUniformContinuousBounded_controls f 1
        (fun x y ↦ truthValue_nndist_le_one (f x) (f y)) huniform }

@[simp]
theorem ofContinuous_apply {arity : ℕ}
    (f : (Fin arity → TruthValue) → TruthValue) (hf : Continuous f)
    (values : Fin arity → TruthValue) : ofContinuous f hf values = f values :=
  rfl

/-- Multiplication by a fixed truth value, as a controlled unary connective. -/
noncomputable def mulLeft (weight : TruthValue) : Connective 1 :=
  ofContinuous (fun values ↦ TruthValue.product weight (values 0)) <| by
    apply Continuous.subtype_mk
    exact continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply (0 : Fin 1)))

@[simp]
theorem mulLeft_apply (weight : TruthValue) (values : Fin 1 → TruthValue) :
    mulLeft weight values = TruthValue.product weight (values 0) :=
  rfl

/-- The unary connective measuring distance from one fixed truth value. -/
noncomputable def distanceFrom (target : TruthValue) : Connective 1 :=
  ofContinuous
    (fun values ↦ TruthValue.metricDistance (values 0) target)
    (by
      apply continuous_induced_rng.2
      exact (continuous_apply 0).dist continuous_const)

@[simp]
theorem distanceFrom_apply (target : TruthValue)
    (values : Fin 1 → TruthValue) :
    distanceFrom target values =
      TruthValue.metricDistance (values 0) target :=
  rfl

/-- The binary connective measuring metric distance between two truth
values. -/
noncomputable def truthValueDistance : Connective 2 :=
  ofContinuous
    (fun values ↦ TruthValue.metricDistance (values 0) (values 1))
    (by
      apply continuous_induced_rng.2
      exact (continuous_apply 0).dist (continuous_apply 1))

@[simp]
theorem truthValueDistance_apply (values : Fin 2 → TruthValue) :
    truthValueDistance values =
      TruthValue.metricDistance (values 0) (values 1) :=
  rfl

/-- The binary connective measuring the positive part of the first value
minus the second. -/
noncomputable def positiveDifference : Connective 2 :=
  ofContinuous
    (fun values ↦ TruthValue.positiveDifference (values 0) (values 1))
    (by
      apply Continuous.subtype_mk
      exact ((continuous_subtype_val.comp (continuous_apply 0)).sub
        (continuous_subtype_val.comp (continuous_apply 1))).max
          continuous_const)

@[simp]
theorem positiveDifference_apply (values : Fin 2 → TruthValue) :
    positiveDifference values =
      TruthValue.positiveDifference (values 0) (values 1) :=
  rfl

/-- The binary arithmetic-average connective. -/
noncomputable def average : Connective 2 :=
  ofContinuous
    (fun values ↦ TruthValue.average (values 0) (values 1))
    (by
      apply Continuous.subtype_mk
      exact ((continuous_subtype_val.comp (continuous_apply 0)).add
        (continuous_subtype_val.comp (continuous_apply 1))).div_const 2)

@[simp]
theorem average_apply (values : Fin 2 → TruthValue) :
    average values = TruthValue.average (values 0) (values 1) :=
  rfl

/-- The finite maximum connective.  In the empty-arity case its value is the
bottom truth value, hence `trueValue`. -/
noncomputable def finiteSup (arity : ℕ) : Connective arity :=
  ofContinuous (fun values ↦ Finset.univ.sup values)
    (Continuous.finset_sup_apply fun i _ ↦ continuous_apply i)

@[simp]
theorem finiteSup_apply {arity : ℕ} (values : Fin arity → TruthValue) :
    finiteSup arity values = Finset.univ.sup values :=
  rfl

theorem finiteSup_le_iff {arity : ℕ} (values : Fin arity → TruthValue)
    (bound : TruthValue) :
    finiteSup arity values ≤ bound ↔ ∀ i, values i ≤ bound := by
  simp [finiteSup]

theorem finiteSup_eq_trueValue_iff {arity : ℕ}
    (values : Fin arity → TruthValue) :
    finiteSup arity values = trueValue ↔
      ∀ i, values i = trueValue := by
  constructor
  · intro h i
    apply le_antisymm
    · exact (finiteSup_le_iff values trueValue).mp h.le i
    · exact bot_le
  · intro h
    apply le_antisymm
    · exact (finiteSup_le_iff values trueValue).mpr fun i ↦ (h i).le
    · exact bot_le

@[simp]
theorem finiteSup_zero : finiteSup 0 default = trueValue := by
  rfl

/-- The finite minimum connective.  In the empty-arity case its value is the
top truth value, hence `falseValue`. -/
noncomputable def finiteInf (arity : ℕ) : Connective arity :=
  ofContinuous (fun values ↦ Finset.univ.inf values)
    (Continuous.finset_inf_apply fun i _ ↦ continuous_apply i)

@[simp]
theorem finiteInf_apply {arity : ℕ} (values : Fin arity → TruthValue) :
    finiteInf arity values = Finset.univ.inf values :=
  rfl

theorem le_finiteInf_iff {arity : ℕ} (values : Fin arity → TruthValue)
    (bound : TruthValue) :
    bound ≤ finiteInf arity values ↔ ∀ i, bound ≤ values i := by
  simp [finiteInf]

/-- A finite minimum is exactly true precisely when at least one input is
exactly true.  This includes the empty-arity case: its minimum is
`falseValue`, and there is no input witnessing exact truth. -/
theorem finiteInf_eq_trueValue_iff {arity : ℕ}
    (values : Fin arity → TruthValue) :
    finiteInf arity values = trueValue ↔
      ∃ i, values i = trueValue := by
  simpa [finiteInf] using
    (Finset.inf_eq_bot_iff (s := Finset.univ) (f := values))

end Connective

end ContinuousLogic
