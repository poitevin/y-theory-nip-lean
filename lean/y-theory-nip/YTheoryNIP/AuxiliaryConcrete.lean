import YTheoryNIP.AuxiliaryNorm
import YTheoryNIP.HilbertCoordinates

/-! Comparison of the auxiliary presentation and the concrete space Y. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula NormFormula.HalfGraph
open HilbertCoordinates
open scoped NNReal RealInnerProductSpace

noncomputable section

def concreteAxes : Axes ℕ HilbertSpace where
  E i := ⟨row i, by simpa using (coordinates_orthonormal ℕ ℕ).norm_eq_one (.inl i) |>.le⟩
  F j := ⟨col j, by simpa using (coordinates_orthonormal ℕ ℕ).norm_eq_one (.inr j) |>.le⟩

abbrev concrete : Structure language := standard concreteAxes

def theory : Theory language := Theory.completeTheory concrete.toPrestructure

theorem q_concrete : q concreteAxes = qSeminorm := by
  classical
  letI : DecidableRel ((· < ·) : ℕ → ℕ → Prop) := fun _ _ => Classical.propDecidable _
  ext x
  rw [q_apply,qSeminorm_apply]
  have hcoord (i j : ℕ) : ⟪x, axesSum concreteAxes i j⟫ = x.fst i + x.snd j := by
    change ⟪x, row i + col j⟫ = _
    rw [inner_add_right,inner_row,inner_col]
  have hb (i : ℕ) : BddAbove
      (Set.range fun j : ℕ => if i < j then |⟪x, axesSum concreteAxes i j⟫| else 0) := by
    refine ⟨Real.sqrt 2 * ‖x‖,Set.forall_mem_range.mpr fun j => ?_⟩
    rw [hcoord]
    split_ifs
    · exact pairSeminorm_le_sqrtTwo_mul_norm _ _ x
    · positivity
  have hc : BddAbove (Set.range fun p : OrderedPair => |x.fst p.val.1 + x.snd p.val.2|) :=
    ⟨Real.sqrt 2 * ‖x‖,Set.forall_mem_range.mpr fun p =>
      pairSeminorm_le_sqrtTwo_mul_norm _ _ x⟩
  apply le_antisymm
  · apply ciSup_le
    intro i
    apply ciSup_le
    intro j
    rw [hcoord]
    by_cases hij : i < j
    · rw [if_pos hij]
      exact le_ciSup hc ⟨(i,j),hij⟩
    · rw [if_neg hij]
      exact (abs_nonneg _).trans (le_ciSup hc ⟨(0,1),by norm_num⟩)
  · apply ciSup_le
    intro p
    have hd : BddAbove (Set.range fun i : ℕ =>
        ⨆ j : ℕ, if i < j then |⟪x, axesSum concreteAxes i j⟫| else 0) := by
      refine ⟨Real.sqrt 2 * ‖x‖,Set.forall_mem_range.mpr fun i => ciSup_le fun j => ?_⟩
      rw [hcoord]
      split_ifs
      · exact pairSeminorm_le_sqrtTwo_mul_norm _ _ x
      · positivity
    refine le_trans ?_ ((le_ciSup (hb p.val.1) p.val.2).trans (le_ciSup hd p.val.1))
    rw [hcoord,if_pos p.property]

/-- The concrete interpreted Banach space is the manuscript's Y. -/
def concreteIso : Interpreted concreteAxes ≃ₗᵢ[ℝ] Y where
  toLinearEquiv := (AugmentedSpace.linearEquiv (q concreteAxes)).trans Y.linearEquivHilbert.symm
  norm_map' x := by
    change yNorm x.val = augmentedNorm (q concreteAxes) x.val
    exact congrArg (fun s => augmentedNorm s x.val) q_concrete.symm

end
end YTheoryNIP.AuxiliaryLanguage
