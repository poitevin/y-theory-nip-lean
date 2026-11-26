import YTheoryNIP.HilbertCoordinates
import NormFormula.Analytic.SeminormRenorm

/-! Supremum of a specified family of two-coordinate sums. -/

namespace YTheoryNIP.CoordinateSeminorm

open HilbertCoordinates
open scoped NNReal ENNReal

noncomputable section

variable {R C T : Type*} (indices : T → R × C)

def coordinate (p : T) (x : Coordinates R C) : ℝ :=
  x.fst (indices p).1 + x.snd (indices p).2

private def term (p : T) : Seminorm ℝ (Coordinates R C) :=
  Seminorm.of (fun x => |coordinate indices p x|)
    (fun x y => by
      have h := abs_add_le (coordinate indices p x) (coordinate indices p y)
      simp only [coordinate, WithLp.add_fst, WithLp.add_snd, lp.coeFn_add, Pi.add_apply] at h ⊢
      convert h using 2
      ring)
    (fun t x => by simp [coordinate, lp.coeFn_smul, Pi.smul_apply, ← mul_add,
      abs_mul, Real.norm_eq_abs])

private theorem term_le (p : T) (x : Coordinates R C) :
    term indices p x ≤ 2 * ‖x‖ := by
  have hr := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    x.fst (indices p).1).trans (WithLp.norm_fst_le _ x)
  have hc := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    x.snd (indices p).2).trans (WithLp.norm_snd_le _ x)
  rw [Real.norm_eq_abs] at hr hc
  exact (abs_add_le _ _).trans (by linarith)

def seminorm : Seminorm ℝ (Coordinates R C) := ⨆ p, term indices p

theorem seminorm_apply (x : Coordinates R C) :
    seminorm indices x = ⨆ p, |coordinate indices p x| := by
  have h : BddAbove (Set.range (term indices)) := by
    refine ⟨(2 : ℝ≥0) • normSeminorm ℝ (Coordinates R C), ?_⟩
    rintro _ ⟨p, rfl⟩ x
    exact term_le indices p x
  rw [seminorm, Seminorm.iSup_apply h]
  rfl

theorem abs_coordinate_le (p : T) (x : Coordinates R C) :
    |coordinate indices p x| ≤ seminorm indices x := by
  rw [seminorm_apply]
  exact le_ciSup (⟨2 * ‖x‖, Set.forall_mem_range.mpr fun p => term_le indices p x⟩) p

theorem seminorm_le [Nonempty T] (x : Coordinates R C) :
    seminorm indices x ≤ 2 * ‖x‖ := by
  rw [seminorm_apply]
  exact ciSup_le (fun p => term_le indices p x)

end
end YTheoryNIP.CoordinateSeminorm
