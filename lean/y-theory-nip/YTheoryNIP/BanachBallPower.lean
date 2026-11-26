import YTheoryNIP.StepOneCoordinates
import YTheoryNIP.IntrinsicFormula
import ContinuousLogic.Los
import ContinuousLogic.Examples.BanachBallElementary

/-! The analytic and completed logical ultrapowers of a real normed space. -/

namespace YTheoryNIP.BanachBallPower

open Filter Set ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open NormFormula NormFormula.BanachUltrapower StepOne
open scoped NNReal ENNReal Topology

noncomputable section

abbrev banachPre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prestructure language :=
  (standardRationalBanachBallStructure (E := E)).toPrestructure

variable {Ω : Type*} (U : Ultrafilter Ω) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev BallFamily (R : ℚ≥0) :=
  ReducedProduct.Representative U (fun _ => (banachPre E)) R

abbrev ballPower := ReducedProduct.completedReducedProduct U (fun _ => (banachPre E))

def ballClass (R : ℚ≥0) (x : BallFamily U E R) : (ballPower U E).Carrier R :=
  (ReducedProduct.rawPrestructure U (fun _ => (banachPre E))).toCompletedCarrier R x

def banachFamily (R : ℚ≥0) (x : BallFamily U E R) : lp (fun _ : Ω => E) ∞ :=
  boundedFamily (fun w => (x w).val) R (fun w => (x w).property)

theorem representative_dist_eq (R : ℚ≥0) (x y : BallFamily U E R) :
    dist x y = dist (ofBounded U (banachFamily U E R x)) (ofBounded U (banachFamily U E R y)) := by
  have h₁ := (NNReal.continuous_coe.continuousAt.tendsto.comp
    (ReducedProduct.tendsto_coordinateNNDist U (fun _ => (banachPre E)) R x y))
  have h₂ := tendsto_norm_ofBounded U (banachFamily U E R x - banachFamily U E R y)
  rw [ofBounded_sub, ← dist_eq_norm] at h₂
  apply tendsto_nhds_unique h₁
  simpa only [Function.comp_apply, coe_nndist, lp.coeFn_sub, Pi.sub_apply,
    banachFamily, boundedFamily_apply, ← dist_eq_norm] using h₂

def extendBall {H : Type*} [MetricSpace H] [CompleteSpace H] (R : ℚ≥0)
    (f : BallFamily U E R → H) : (ballPower U E).Carrier R → H :=
  UniformSpace.Completion.extension (SeparationQuotient.lift' f)

theorem extendBall_apply {H : Type*} [MetricSpace H] [CompleteSpace H] (R : ℚ≥0)
    {f : BallFamily U E R → H} (hf : UniformContinuous f) (x : BallFamily U E R) :
    extendBall U E R f (ballClass U E R x) = f x := by
  change UniformSpace.Completion.extension (SeparationQuotient.lift' f)
    (↑(SeparationQuotient.mk x) : UniformSpace.Completion (SeparationQuotient (BallFamily U E R))) = f x
  exact (UniformSpace.Completion.extension_coe (SeparationQuotient.uniformContinuous_lift' f)
    (SeparationQuotient.mk x)).trans (SeparationQuotient.lift'_mk hf x)

private theorem banachRepresentative_isometry (R : ℚ≥0) :
    Isometry (fun x : BallFamily U E R => ofBounded U (banachFamily U E R x)) :=
  Isometry.of_dist_eq fun x y => (representative_dist_eq U E R x y).symm

/-- The logical sort embeds isometrically in the analytic Banach ultrapower. -/
def ballToBanach (R : ℚ≥0) : (ballPower U E).Carrier R → BanachUltrapower U E :=
  extendBall U E R (fun x => ofBounded U (banachFamily U E R x))

theorem ballToBanach_isometry (R : ℚ≥0) : Isometry (ballToBanach U E R) := by
  apply Isometry.completion_extension
  apply Isometry.of_dist_eq
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  let f (z : BallFamily U E R) := ofBounded U (banachFamily U E R z)
  change dist (SeparationQuotient.lift' f (SeparationQuotient.mk a))
    (SeparationQuotient.lift' f (SeparationQuotient.mk b)) =
    dist (SeparationQuotient.mk a) (SeparationQuotient.mk b)
  have hi : Isometry f := banachRepresentative_isometry U E R
  rw [SeparationQuotient.lift'_mk hi.uniformContinuous,
    SeparationQuotient.lift'_mk hi.uniformContinuous, SeparationQuotient.dist_mk]
  exact hi.dist_eq a b

@[simp] theorem ballToBanach_ballClass (R : ℚ≥0) (x : BallFamily U E R) :
    ballToBanach U E R (ballClass U E R x) = ofBounded U (banachFamily U E R x) :=
  extendBall_apply U E R (banachRepresentative_isometry U E R).uniformContinuous x

theorem norm_ballToBanach_le (R : ℚ≥0) (x : (ballPower U E).Carrier R) :
    ‖ballToBanach U E R x‖ ≤ (R : ℝ) := by
  apply isClosed_property
    ((ReducedProduct.rawPrestructure U (fun _ => (banachPre E))).denseRange_toCompletedCarrier R)
    (isClosed_le ((ballToBanach_isometry U E R).continuous.norm) continuous_const) ?_ x
  intro a
  change ‖ballToBanach U E R (ballClass U E R a)‖ ≤ _
  rw [ballToBanach_ballClass]
  exact norm_ofBounded_le U _ (.of_forall fun w => (a w).property)

private theorem exists_ballClass_of_norm_lt (R : ℚ≥0) (x : lp (fun _ : Ω => E) ∞)
    (hx : ‖ofBounded U x‖ < R) :
    ∃ y : BallFamily U E R, ballToBanach U E R (ballClass U E R y) = ofBounded U x := by
  let y (w : Ω) : RationalNormBall E R :=
    if h : ‖x w‖ ≤ (R : ℝ) then ⟨x w, h⟩ else rationalBallZero R
  refine ⟨y, ?_⟩
  rw [ballToBanach_ballClass]
  apply ofBounded_eq_of_eventuallyEq U
  filter_upwards [(tendsto_norm_ofBounded U x).eventually_lt_const hx] with w hw
  change (y w).val = x w
  unfold y
  rw [dif_pos hw.le]

/-- Every point of an analytic rational closed ball has a logical representative
in the completion of that sort. -/
theorem range_ballToBanach (R : ℚ≥0) :
    Set.range (ballToBanach U E R) = Metric.closedBall 0 (R : ℝ) := by
  have hc : IsClosed (Set.range (ballToBanach U E R)) :=
    (ballToBanach_isometry U E R).isUniformInducing.isComplete_range.isClosed
  apply subset_antisymm
  · rintro _ ⟨a, rfl⟩
    simpa [Metric.mem_closedBall] using norm_ballToBanach_le U E R a
  intro x hx
  have hx' : ‖x‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall] using hx
  by_cases hR : R = 0
  · subst R
    have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hx') (norm_nonneg _))
    let a := ballClass U E 0 (fun _ => rationalBallZero 0)
    refine ⟨a, ?_⟩
    rw [hx0]
    exact norm_eq_zero.mp (le_antisymm (by simpa using norm_ballToBanach_le U E 0 a) (norm_nonneg _))
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR
  have hopen : Metric.ball (0 : BanachUltrapower U E) R ⊆
      closure (Set.range (ballToBanach U E R)) := by
    intro y hy
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hy' : ‖y‖ < (R : ℝ) := by simpa [Metric.mem_ball] using hy
    have hd : DenseRange (ofBounded U : lp (fun _ : Ω => E) ∞ → BanachUltrapower U E) :=
      UniformSpace.Completion.denseRange_coe.comp (UltraSequence.equiv U).symm.surjective.denseRange
        (UniformSpace.Completion.continuous_coe _)
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hd y (min ε ((R : ℝ) - ‖y‖))
      (lt_min hε (sub_pos.mpr hy'))
    have hn : ‖ofBounded U a‖ < (R : ℝ) := by
      have h := (lt_min_iff.mp ha).2
      rw [dist_comm, dist_eq_norm] at h
      linarith [norm_sub_norm_le (ofBounded U a) y]
    obtain ⟨b, hb⟩ := exists_ballClass_of_norm_lt U E R a hn
    exact ⟨ofBounded U a, ⟨ballClass U E R b, hb⟩, (lt_min_iff.mp ha).1⟩
  have hsubset := closure_minimal hopen (isClosed_closure : IsClosed (closure (Set.range (ballToBanach U E R))))
  rw [closure_ball _ hR', hc.closure_eq] at hsubset
  exact hsubset hx

/-- The sortwise isometric equivalence, including the closed boundary of each ball. -/
def ballPowerSortEquiv (R : ℚ≥0) :
    (ballPower U E).Carrier R ≃ RationalNormBall (BanachUltrapower U E) R :=
  Equiv.ofBijective (fun x => ⟨ballToBanach U E R x, norm_ballToBanach_le U E R x⟩) (by
    constructor
    · intro x y h
      apply (ballPower U E).eq_of_nndist_eq_zero
      have he : ballToBanach U E R x = ballToBanach U E R y := congrArg Subtype.val h
      rw [← (ballToBanach_isometry U E R).nndist_eq, he, nndist_self]
    · intro x
      have hx : x.val ∈ Metric.closedBall (0 : BanachUltrapower U E) (R : ℝ) := by
        simpa [Metric.mem_closedBall] using x.property
      rw [← range_ballToBanach U E R] at hx
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, Subtype.ext ha⟩)

abbrev analyticPowerPre : Prestructure language :=
  (standardRationalBanachBallStructure (E := BanachUltrapower U E)).toPrestructure

private theorem ballPower_map_function {n : ℕ} {Γ : Context language n} {r : ℚ≥0}
    (symbol : language.Function (arity := n) Γ r)
    (args : (ballPower U E).toPrestructure.Assignment Γ) :
    ballPowerSortEquiv U E r ((ballPower U E).toPrestructure.functionInterpretation symbol args) =
      (analyticPowerPre U E).functionInterpretation symbol (fun i => ballPowerSortEquiv U E (Γ i) (args i)) := by
  let M := ReducedProduct.rawPrestructure U (fun _ => (banachPre E))
  let N := (ballPower U E).toPrestructure
  let g (args : N.Assignment Γ) : (analyticPowerPre U E).Assignment Γ :=
    fun i => ballPowerSortEquiv U E (Γ i) (args i)
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    exact (show Continuous (ballPowerSortEquiv U E (Γ i)) from
      (ballToBanach_isometry U E _).continuous.subtype_mk _).comp (continuous_apply i)
  have h₁ : Continuous (fun args : N.Assignment Γ =>
      ballToBanach U E r (N.functionInterpretation symbol args)) :=
    (ballToBanach_isometry U E r).continuous.comp (N.function_controls symbol).uniformContinuous.continuous
  have h₂ : Continuous (fun args : N.Assignment Γ =>
      ((analyticPowerPre U E).functionInterpretation symbol (g args)).val) :=
    continuous_subtype_val.comp (((analyticPowerPre U E).function_controls symbol).uniformContinuous.continuous.comp hg)
  apply Subtype.ext
  apply isClosed_property M.denseRange_toCompletedAssignment (isClosed_eq h₁ h₂) ?_ args
  intro a
  have hs := M.completedFunctionInterpretation_toCompletedAssignment symbol a
  change N.functionInterpretation symbol (M.toCompletedAssignment a) =
    ballClass U E r (fun w => (banachPre E).functionInterpretation symbol (fun i => a i w)) at hs
  change ballToBanach U E r (N.functionInterpretation symbol (M.toCompletedAssignment a)) =
    ((analyticPowerPre U E).functionInterpretation symbol (g (M.toCompletedAssignment a))).val
  rw [hs, ballToBanach_ballClass]
  cases symbol with
  | inclusion h =>
    change ofBounded U _ = ballToBanach U E _ (ballClass U E _ (a 0))
    rw [ballToBanach_ballClass]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
  | zero radius =>
    change ofBounded U _ = 0
    apply norm_eq_zero.mp
    apply norm_ofBounded_eq U
    exact .of_forall fun _ => norm_zero
  | neg radius =>
    change ofBounded U _ = -ballToBanach U E _ (ballClass U E _ (a 0))
    rw [ballToBanach_ballClass, ← neg_one_smul ℝ, ← ofBounded_smul]
    apply ofBounded_eq_of_eventuallyEq U
    exact .of_forall fun w => by
      change -(a 0 w).val = (-1 : ℝ) • (a 0 w).val
      rw [neg_one_smul]
  | add r s =>
    change ofBounded U _ = ballToBanach U E r (ballClass U E r (a 0)) +
      ballToBanach U E s (ballClass U E s (a 1))
    rw [ballToBanach_ballClass, ballToBanach_ballClass, ← ofBounded_add]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
  | smul q r =>
    change ofBounded U _ = (q : ℝ) • ballToBanach U E r (ballClass U E r (a 0))
    rw [ballToBanach_ballClass, ← ofBounded_smul]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

/-- The analytic Banach ultrapower with its pure rational-ball structure is
isomorphic to the completed logical ultrapower for the very same ultrafilter. -/
def ballPowerIso : ContinuousLogic.Isomorphism (ballPower U E).toPrestructure (analyticPowerPre U E) where
  toFun := fun r x => ballPowerSortEquiv U E r x
  isometry r := Isometry.of_dist_eq (ballToBanach_isometry U E r).dist_eq
  map_function := ballPower_map_function U E
  map_predicate := nofun
  bijective r := (ballPowerSortEquiv U E r).bijective


/-- The diagonal embedding into the analytic ultrapower, in the pure ball language. -/
def diagonalElementary : ElementaryEmbedding (banachPre E) (analyticPowerPre U E) :=
  (ElementaryEmbedding.ofIsomorphism (ballPowerIso U E)).comp
    (ReducedProduct.diagonalCompletedElementaryEmbedding U (banachPre E))

theorem diagonalElementary_val (R : ℚ≥0) (x : RationalNormBall E R) :
    (diagonalElementary U E R x).val =
      ofBounded U (boundedFamily (fun _ : Ω => x.val) R (fun _ => x.property)) := by
  change ballToBanach U E R (ballClass U E R (fun _ => x)) = _
  rw [ballToBanach_ballClass]
  rfl

abbrev ballEmbedding {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) :
    Embedding (banachPre E) (banachPre F) :=
  standardRationalBanachBallEmbedding f

def ballElementaryOfEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    ElementaryEmbedding (banachPre E) (banachPre F) :=
  standardRationalBanachBallElementaryEmbedding e.toLinearIsometry e.surjective.denseRange


end
end YTheoryNIP.BanachBallPower
