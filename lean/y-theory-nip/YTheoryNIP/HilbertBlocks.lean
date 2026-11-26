import YTheoryNIP.HilbertCoordinates
import Mathlib.Logic.Equiv.Fin.Basic

/-! Disjoint normalized blocks in the row coordinate space. -/

namespace YTheoryNIP.HilbertBlocks

open HilbertCoordinates
open scoped RealInnerProductSpace ENNReal

noncomputable section

variable {I J : Type*} (e : ℕ ≃ I) (n : ℕ) [NeZero n]

def blockIndex : ℕ × Fin n ≃ I := (Nat.divModEquiv n).symm.trans e

def blockVector (m : ℕ) : Coordinates I J :=
  (1 / Real.sqrt (n : ℝ)) • ∑ r : Fin n, row (blockIndex e n (m, r))

private theorem block_inner_row (m : ℕ) (p : ℕ × Fin n) :
    ⟪blockVector (J := J) e n m, row (blockIndex e n p)⟫ =
      if m = p.1 then 1 / Real.sqrt (n : ℝ) else 0 := by
  classical
  rcases p with ⟨k,s⟩
  rw [blockVector, real_inner_smul_left, sum_inner]
  have he (r : Fin n) :
      ⟪row (J := J) (blockIndex e n (m,r)), row (blockIndex e n (k,s))⟫ =
        if (m,r) = (k,s) then 1 else 0 := by
    rw [inner_row]
    change unit (blockIndex e n (m,r)) (blockIndex e n (k,s)) = _
    rw [unit_apply]
    by_cases h : (m,r) = (k,s) <;> simp [h, (blockIndex e n).injective.eq_iff]
  simp_rw [he, Prod.mk.injEq]
  by_cases hm : m = k
  · simp [hm]
  · simp [hm]

private theorem block_inner_col (m : ℕ) (j : J) :
    ⟪blockVector e n m, col j⟫ = 0 := by
  rw [blockVector, real_inner_smul_left, sum_inner]
  have h (r : Fin n) : ⟪row (blockIndex e n (m,r)), col j⟫ = 0 := by
    rw [inner_col]
    rfl
  simp [h]

theorem block_orthonormal : Orthonormal ℝ (blockVector (J := J) e n) := by
  classical
  rw [orthonormal_iff_ite]
  intro m k
  nth_rw 2 [blockVector]
  rw [real_inner_smul_right, inner_sum]
  simp_rw [block_inner_row e n m]
  by_cases hm : m = k
  · simp only [hm, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hs := Real.sq_sqrt hn.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn)]
    nlinarith
  · simp [hm]

/-- The isometry taking each standard unit to its normalized block average. -/
def blockIsometry : L2 ℕ →ₗᵢ[ℝ] Coordinates I J :=
  synthesize (block_orthonormal (J := J) e n)

theorem blockIsometry_unit (m : ℕ) :
    blockIsometry (J := J) e n (unit m) = blockVector e n m := by
  classical
  rw [blockIsometry, synthesize, unit, OrthogonalFamily.linearIsometry_apply_single]
  simp

theorem blockIsometry_inner_row (x : L2 ℕ) (i : I) :
    ⟪blockIsometry (J := J) e n x, row i⟫ =
      x ((blockIndex e n).symm i).1 / Real.sqrt (n : ℝ) := by
  classical
  let p := (blockIndex e n).symm i
  have hi : blockIndex e n p = i := (blockIndex e n).apply_symm_apply i
  have hs := (synthesize_hasSum (block_orthonormal (J := J) e n) x).mapL
    (innerSL ℝ (row (J := J) i))
  change HasSum (fun m => ⟪row i, x m • blockVector (J := J) e n m⟫)
    ⟪row i, blockIsometry e n x⟫ at hs
  have hterm (m : ℕ) : ⟪row (J := J) i, x m • blockVector e n m⟫ =
      if m = p.1 then x p.1 / Real.sqrt (n : ℝ) else 0 := by
    rw [real_inner_comm (x m • blockVector e n m) (row i), real_inner_smul_left, ← hi,
      block_inner_row]
    by_cases hm : m = p.1 <;> simp [hm, div_eq_mul_inv]
  simp_rw [hterm] at hs
  rw [real_inner_comm (blockIsometry (J := J) e n x) (row i)] at hs
  exact hs.unique (hasSum_ite_eq p.1 _)

theorem blockIsometry_row_bound (x : L2 ℕ) (i : I) {C : ℝ} (hx : ‖x‖ ≤ C) :
    |⟪blockIsometry (J := J) e n x, row i⟫| ≤ C / Real.sqrt (n : ℝ) := by
  rw [blockIsometry_inner_row, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [Real.norm_eq_abs] using
    (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x ((blockIndex e n).symm i).1).trans hx

theorem blockIsometry_inner_col (x : L2 ℕ) (j : J) :
    ⟪blockIsometry e n x, col j⟫ = 0 := by
  have hs := (synthesize_hasSum (block_orthonormal (J := J) e n) x).mapL
    (innerSL ℝ (col (I := I) j))
  change HasSum (fun m => ⟪col j, x m • blockVector (J := J) e n m⟫)
    ⟪col j, blockIsometry e n x⟫ at hs
  have hterm (m : ℕ) : ⟪col (I := I) j, x m • blockVector e n m⟫ = 0 := by
    rw [real_inner_comm (x m • blockVector e n m) (col j), real_inner_smul_left,
      block_inner_col, mul_zero]
  simp_rw [hterm] at hs
  rw [real_inner_comm (blockIsometry (I := I) e n x) (col j)] at hs
  exact hs.unique hasSum_zero

end
end YTheoryNIP.HilbertBlocks
