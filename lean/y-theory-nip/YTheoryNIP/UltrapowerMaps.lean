import YTheoryNIP.StepOneCoordinates
import Mathlib.Analysis.Normed.Operator.Extend

/-! Uniformly bounded coordinate maps on completed analytic ultrapowers. -/

namespace YTheoryNIP.UltrapowerMaps

open NormFormula NormFormula.BanachUltrapower StepOne Filter
open scoped ENNReal Topology

noncomputable section

variable {Ω E F G : Type*} (U : Ultrafilter Ω)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def mapFamily (T : Ω → E →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i x, ‖T i x‖ ≤ C * ‖x‖) (x : lp (fun _ : Ω => E) ∞) :
    lp (fun _ : Ω => F) ∞ :=
  boundedFamily (fun i => T i (x i)) (C * ‖x‖) fun i =>
    (hT i (x i)).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x i) hC)

private def onSequences (T : Ω → E →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i x, ‖T i x‖ ≤ C * ‖x‖) :
    UltraSequence U E →L[ℝ] BanachUltrapower U F :=
  (show UltraSequence U E →ₗ[ℝ] BanachUltrapower U F from
    { toFun := fun x => ofBounded U (mapFamily T C hC hT x.bounded)
      map_add' := by
        intro x y
        rw [← ofBounded_add]
        apply ofBounded_eq_of_eventuallyEq U
        exact .of_forall fun i => (T i).map_add (x.bounded i) (y.bounded i)
      map_smul' := by
        intro r x
        rw [← ofBounded_smul]
        apply ofBounded_eq_of_eventuallyEq U
        exact .of_forall fun i => (T i).map_smul r (x.bounded i) }).mkContinuous C (fun x =>
    le_of_tendsto_of_tendsto (tendsto_norm_ofBounded U (mapFamily T C hC hT x.bounded))
      ((UltraSequence.tendsto_norm U x).const_mul C) (.of_forall fun i => hT i (x.bounded i)))

def map (T : Ω → E →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i x, ‖T i x‖ ≤ C * ‖x‖) :
    BanachUltrapower U E →L[ℝ] BanachUltrapower U F :=
  (onSequences U T C hC hT).extend UniformSpace.Completion.toComplL

@[simp] theorem map_ofBounded (T : Ω → E →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i x, ‖T i x‖ ≤ C * ‖x‖) (x : lp (fun _ : Ω => E) ∞) :
    map U T C hC hT (ofBounded U x) = ofBounded U (mapFamily T C hC hT x) :=
  (onSequences U T C hC hT).extend_eq UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) ⟨x⟩

theorem denseRange_ofBounded :
    DenseRange (ofBounded U : lp (fun _ : Ω => E) ∞ → BanachUltrapower U E) :=
  UniformSpace.Completion.denseRange_coe.comp (UltraSequence.equiv U).symm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

def mapL (T : E →L[ℝ] F) : BanachUltrapower U E →L[ℝ] BanachUltrapower U F :=
  map U (fun _ => T.toLinearMap) ‖T‖ (norm_nonneg _) (fun _ => T.le_opNorm)

def diagonal (x : E) : BanachUltrapower U E :=
  ofBounded U (boundedFamily (fun _ : Ω => x) ‖x‖ (fun _ => le_rfl))

def diagonalIsometry : E →ₗᵢ[ℝ] BanachUltrapower U E where
  toFun := diagonal U
  map_add' x y := by
    unfold diagonal
    rw [← ofBounded_add]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
  map_smul' r x := by
    unfold diagonal
    rw [← ofBounded_smul]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
  norm_map' x := norm_ofBounded_eq U _ (.of_forall fun _ => rfl)

theorem mapL_diagonal (T : E →L[ℝ] F) (x : E) :
    mapL U T (diagonal U x) = diagonal U (T x) := by
  unfold mapL diagonal
  rw [map_ofBounded]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

def mapIsometry (T : Ω → E →ₗᵢ[ℝ] F) :
    BanachUltrapower U E →ₗᵢ[ℝ] BanachUltrapower U F where
  toLinearMap := (map U (fun i => (T i).toLinearMap) 1 zero_le_one
    (fun i x => by simp)).toLinearMap
  norm_map' y := by
    let L := map U (fun i => (T i).toLinearMap) 1 zero_le_one (fun i x => by simp)
    change ‖L y‖ = ‖y‖
    apply isClosed_property (denseRange_ofBounded (E := E) U)
      (isClosed_eq L.continuous.norm continuous_norm) ?_ y
    intro x
    unfold L
    rw [map_ofBounded]
    apply tendsto_nhds_unique (l := (U : Filter Ω))
    · have h := tendsto_norm_ofBounded U
        (mapFamily (fun i => (T i).toLinearMap) 1 zero_le_one (fun i x => by simp) x)
      exact h.congr (fun i => (T i).norm_map (x i))
    · exact tendsto_norm_ofBounded U x

@[simp] theorem mapIsometry_ofBounded (T : Ω → E →ₗᵢ[ℝ] F) (x : lp (fun _ : Ω => E) ∞) :
    mapIsometry U T (ofBounded U x) =
      ofBounded U (boundedFamily (fun i => T i (x i)) ‖x‖
        (fun i => by simpa using lp.norm_apply_le_norm (by simp) x i)) := by
  change map U (fun i => (T i).toLinearMap) 1 zero_le_one _ (ofBounded U x) = _
  rw [map_ofBounded]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

def mapEquiv (T : E ≃L[ℝ] F) : BanachUltrapower U E ≃L[ℝ] BanachUltrapower U F where
  toLinearEquiv :=
    { (mapL U (T : E →L[ℝ] F)).toLinearMap with
      invFun := mapL U (T.symm : F →L[ℝ] E)
      left_inv := by
        intro x
        change mapL U (T.symm : F →L[ℝ] E) (mapL U (T : E →L[ℝ] F) x) = x
        apply isClosed_property (denseRange_ofBounded (E := E) U)
          (isClosed_eq ((mapL U (T.symm : F →L[ℝ] E)).continuous.comp
            (mapL U (T : E →L[ℝ] F)).continuous) continuous_id) ?_ x
        intro a
        simp only [Function.comp_apply, mapL, map_ofBounded]
        exact ofBounded_eq_of_eventuallyEq U (.of_forall fun i => T.symm_apply_apply (a i))
      right_inv := by
        intro x
        change mapL U (T : E →L[ℝ] F) (mapL U (T.symm : F →L[ℝ] E) x) = x
        apply isClosed_property (denseRange_ofBounded (E := F) U)
          (isClosed_eq ((mapL U (T : E →L[ℝ] F)).continuous.comp
            (mapL U (T.symm : F →L[ℝ] E)).continuous) continuous_id) ?_ x
        intro a
        simp only [Function.comp_apply, mapL, map_ofBounded]
        exact ofBounded_eq_of_eventuallyEq U (.of_forall fun i => T.apply_symm_apply (a i)) }
  continuous_toFun := (mapL U _).continuous
  continuous_invFun := (mapL U _).continuous

/-- A fixed surjective linear isometry induces a surjective linear isometry on completions. -/
def mapIsometryEquiv (E₀ : E ≃ₗᵢ[ℝ] F) : BanachUltrapower U E ≃ₗᵢ[ℝ] BanachUltrapower U F := by
  let L := mapIsometry U (fun _ => E₀.toLinearIsometry)
  let T := mapEquiv U E₀.toContinuousLinearEquiv
  refine LinearIsometryEquiv.ofSurjective L ?_
  have h : ∀ x, L x = T x := by
    intro x
    apply isClosed_property (denseRange_ofBounded U)
      (isClosed_eq L.continuous T.continuous) ?_ x
    intro a
    rw [show L (ofBounded U a) = _ from mapIsometry_ofBounded U _ a]
    change _ = mapL U (E₀.toContinuousLinearEquiv : E →L[ℝ] F) (ofBounded U a)
    unfold mapL
    rw [map_ofBounded]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
  exact fun x => ⟨T.symm x, (h _).trans (T.apply_symm_apply x)⟩

theorem mapIsometryEquiv_diagonal (E₀ : E ≃ₗᵢ[ℝ] F) (x : E) :
    mapIsometryEquiv U E₀ (diagonal U x) = diagonal U (E₀ x) := by
  change mapIsometry U (fun _ => E₀.toLinearIsometry) (ofBounded U _) = ofBounded U _
  rw [mapIsometry_ofBounded]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

end
end YTheoryNIP.UltrapowerMaps
