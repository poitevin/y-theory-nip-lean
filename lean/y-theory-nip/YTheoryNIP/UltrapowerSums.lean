import YTheoryNIP.UltrapowerMaps
import YTheoryNIP.HilbertCoordinates

/-! The two-factor Hilbert sum and completed analytic ultrapowers commute. -/

namespace YTheoryNIP.UltrapowerMaps

open NormFormula NormFormula.BanachUltrapower StepOne Filter
open scoped ENNReal Topology

noncomputable section

variable {Ω E F : Type*} (U : Ultrafilter Ω)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "EU" => BanachUltrapower U E
local notation "FU" => BanachUltrapower U F
local notation "S" => WithLp 2 (E × F)
local notation "SU" => BanachUltrapower U S
local notation "T" => WithLp 2 (EU × FU)

def splitL : SU →L[ℝ] T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ EU FU).symm.toContinuousLinearMap.comp
    ((mapL U (WithLp.fstL 2 ℝ E F)).prod (mapL U (WithLp.sndL 2 ℝ E F)))

theorem splitL_fst (x : SU) :
    (splitL U x : T).fst = mapL U (WithLp.fstL 2 ℝ E F) x := rfl

theorem splitL_snd (x : SU) :
    (splitL U x : T).snd = mapL U (WithLp.sndL 2 ℝ E F) x := rfl

private theorem splitL_norm (x : SU) : ‖(splitL U x : T)‖ = ‖x‖ := by
  apply isClosed_property (denseRange_ofBounded (E := S) U)
    (isClosed_eq (splitL U (E := E) (F := F)).continuous.norm continuous_norm) ?_ x
  intro a
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, splitL_fst, splitL_snd]
  simp only [mapL, map_ofBounded]
  apply tendsto_nhds_unique (l := (U : Filter Ω))
  · refine ((tendsto_norm_ofBounded U _).pow 2).add ((tendsto_norm_ofBounded U _).pow 2)
  · exact ((tendsto_norm_ofBounded U a).pow 2).congr
      (fun w => WithLp.prod_norm_sq_eq_of_L2 (a w))

private def inlL : E →L[ℝ] S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E F)

private def inrL : F →L[ℝ] S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ E F)

private theorem splitL_inl (x : EU) :
    splitL U (mapL U (inlL (E := E) (F := F)) x) = WithLp.toLp 2 (x, 0) := by
  let L := splitL (E := E) (F := F) U
  let M := mapL U (inlL (E := E) (F := F))
  have hcont : Continuous (fun x : EU => (WithLp.toLp 2 (x, (0 : FU)))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ EU FU).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  apply isClosed_property (denseRange_ofBounded (E := E) U)
    (isClosed_eq (L.continuous.comp M.continuous) hcont) ?_ x
  intro a
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (splitL U (mapL U inlL (ofBounded U a)) : T).fst = ofBounded U a
    simp only [splitL_fst, mapL, map_ofBounded]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)
  · change (splitL U (mapL U inlL (ofBounded U a)) : T).snd = 0
    simp only [splitL_snd, mapL, map_ofBounded]
    exact norm_eq_zero.mp (norm_ofBounded_eq U _ (.of_forall fun _ => norm_zero))

private theorem splitL_inr (x : FU) :
    splitL U (mapL U (inrL (E := E) (F := F)) x) = WithLp.toLp 2 (0, x) := by
  let L := splitL (E := E) (F := F) U
  let M := mapL U (inrL (E := E) (F := F))
  have hcont : Continuous (fun x : FU => (WithLp.toLp 2 ((0 : EU), x))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ EU FU).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  apply isClosed_property (denseRange_ofBounded (E := F) U)
    (isClosed_eq (L.continuous.comp M.continuous) hcont) ?_ x
  intro a
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (splitL U (mapL U inrL (ofBounded U a)) : T).fst = 0
    simp only [splitL_fst, mapL, map_ofBounded]
    exact norm_eq_zero.mp (norm_ofBounded_eq U _ (.of_forall fun _ => norm_zero))
  · change (splitL U (mapL U inrL (ofBounded U a)) : T).snd = ofBounded U a
    simp only [splitL_snd, mapL, map_ofBounded]
    exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

def splitIso : SU ≃ₗᵢ[ℝ] T :=
  LinearIsometryEquiv.ofSurjective ⟨(splitL U).toLinearMap, splitL_norm U⟩ (by
    intro x
    refine ⟨mapL U inlL x.fst + mapL U inrL x.snd, ?_⟩
    change splitL U _ = _
    rw [map_add, splitL_inl, splitL_inr]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change x.fst + 0 = x.fst
      exact add_zero _
    · change 0 + x.snd = x.snd
      exact zero_add _)

theorem splitIso_diagonal (x : S) :
    splitIso U (diagonal U x) = WithLp.toLp 2 (diagonal U x.fst, diagonal U x.snd) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact mapL_diagonal U (WithLp.fstL 2 ℝ E F) x
  · exact mapL_diagonal U (WithLp.sndL 2 ℝ E F) x

end
end YTheoryNIP.UltrapowerMaps
