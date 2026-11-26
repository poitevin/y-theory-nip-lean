import YTheoryNIP.OmittedColumnPower
import YTheoryNIP.HilbertBlocks
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Denumerable

/-! Block averages give a Hilbert ultrapower inside the invisible complement. -/

namespace YTheoryNIP.UltrapowerBlocks

open HilbertCoordinates HilbertBlocks OmittedColumnPower UltrapowerMaps StepOne
open NormFormula NormFormula.BanachUltrapower Filter
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

variable {I : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
variable (e : ℕ ≃ I) (U : Ultrafilter ℕ)

def blockPower : BanachUltrapower U (L2 ℕ) →ₗᵢ[ℝ] Power (I := I) U :=
  mapIsometry U fun n => blockIsometry e (n + 1)

theorem bound_tendsto (C : ℝ) :
    Tendsto (fun n : ℕ => C / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.sqrt_zero] at h
  have h' := h.const_mul C
  rw [mul_zero] at h'
  convert h' using 1
  funext n
  change C / Real.sqrt ((n + 1 : ℕ) : ℝ) = C * Real.sqrt (1 / ((n : ℝ) + 1))
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Nat.cast_succ]
  ring

omit [NoMaxOrder I] in
theorem blockPower_mem_D (hU : (U : Filter ℕ) ≤ atTop)
    (x : BanachUltrapower U (L2 ℕ)) : blockPower e U x ∈ D U := by
  apply isClosed_property (denseRange_ofBounded (E := L2 ℕ) U)
    ((A (I := I) U).isClosed_orthogonal.preimage (blockPower e U).continuous) ?_ x
  intro a
  apply (mem_D_iff U _).mpr
  intro i
  let b := boundedFamily
    (fun n => blockIsometry (J := OmittedColumn.Columns I) e (n + 1) (a n)) ‖a‖
    (fun n => by simpa using lp.norm_apply_le_norm (by simp) a n)
  have hb : blockPower e U (ofBounded U a) = ofBounded U b :=
    mapIsometry_ofBounded U _ a
  rw [hb]
  rcases i with i | i
  · induction i using Germ.inductionOn with
    | _ r =>
      have hx := tendsto_inner_ofBounded U b
        (boundedFamily (fun w => (row (r w) : OmittedColumn.Space I)) 1
          (fun w => ((coordinates_orthonormal I (OmittedColumn.Columns I)).norm_eq_one (.inl (r w))).le))
      change Tendsto (fun w => ⟪blockIsometry e (w + 1) (a w), row (r w)⟫) U
        (𝓝 ⟪ofBounded U b, indexedFamily U (.inl (r : GermOf U I))⟫) at hx
      have ht := (bound_tendsto ‖a‖).mono_left hU
      have hz := le_of_tendsto_of_tendsto hx.abs ht (.of_forall fun w =>
        blockIsometry_row_bound (J := OmittedColumn.Columns I) e (w + 1) (a w) (r w)
          (lp.norm_apply_le_norm (by simp) a w))
      exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
  · induction i using Germ.inductionOn with
    | _ c =>
      have hx := tendsto_inner_ofBounded U b
        (boundedFamily (fun w => (col (c w) : OmittedColumn.Space I)) 1
          (fun w => ((coordinates_orthonormal I (OmittedColumn.Columns I)).norm_eq_one (.inr (c w))).le))
      change Tendsto (fun w => ⟪blockIsometry e (w + 1) (a w), col (c w)⟫) U
        (𝓝 ⟪ofBounded U b, indexedFamily U (.inr (c : GermOf U (OmittedColumn.Columns I)))⟫) at hx
      exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun w =>
        (blockIsometry_inner_col e (w + 1) (a w) (c w)).symm)

/-- The block isometry lands in the closed orthogonal complement on the completed power. -/
def intoD (hU : (U : Filter ℕ) ≤ atTop) : BanachUltrapower U (L2 ℕ) →ₗᵢ[ℝ] D (I := I) U where
  toLinearMap := (blockPower e U).toLinearMap.codRestrict _ (blockPower_mem_D e U hU)
  norm_map' x := (blockPower e U).norm_map x

theorem exists_nonprincipal : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.exists_ultrafilter_le cofinite

end
end YTheoryNIP.UltrapowerBlocks
