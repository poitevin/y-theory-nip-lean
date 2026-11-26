import YTheoryNIP.CoordinateSeminorm
import YTheoryNIP.GraphIndices
import NormFormula.Analytic.SeminormRenorm

/-! The coordinate model with its least column omitted, over a general linear order. -/

namespace YTheoryNIP.OmittedColumn

open HilbertCoordinates NormFormula
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable (I : Type*) [LinearOrder I] [OrderBot I]

abbrev Columns := {j : I // ⊥ < j}
abbrev Space := Coordinates I (Columns I)

def pairIndices (p : CellGraph.Cell I) : I × Columns I :=
  (p.row, ⟨p.col, bot_lt_of_lt p.row_lt_col⟩)

abbrev coordinate := CoordinateSeminorm.coordinate (pairIndices I)
abbrev q := CoordinateSeminorm.seminorm (pairIndices I)

theorem q_apply (x : Space I) : q I x = ⨆ p, |coordinate I p x| :=
  CoordinateSeminorm.seminorm_apply _ x

theorem abs_coordinate_le_q (p : CellGraph.Cell I) (x : Space I) :
    |coordinate I p x| ≤ q I x :=
  CoordinateSeminorm.abs_coordinate_le _ p x

variable [NoMaxOrder I]

theorem q_le (x : Space I) : q I x ≤ 2 * ‖x‖ := by
  obtain ⟨j, hj⟩ := exists_gt (⊥ : I)
  letI : Nonempty (CellGraph.Cell I) := ⟨⟨⊥, j, hj⟩⟩
  exact CoordinateSeminorm.seminorm_le _ x

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]

abbrev HilbertSum := WithLp 2 (Space I × K)

def sumQ : Seminorm ℝ (HilbertSum I K) := (q I).comp (WithLp.fstL 2 ℝ (Space I) K).toLinearMap

theorem sumQ_le (x : HilbertSum I K) : sumQ I K x ≤ 2 * ‖x‖ :=
  (q_le I x.fst).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ x) (by norm_num))

abbrev BanachSum := AugmentedSpace (sumQ I K)

def hilbertEquiv : BanachSum I K ≃L[ℝ] HilbertSum I K :=
  AugmentedSpace.continuousLinearEquiv (sumQ I K) (by norm_num) (sumQ_le I K)

omit [NoMaxOrder I] in
theorem norm_sq (x : BanachSum I K) :
    ‖x‖ ^ 2 = ‖x.val‖ ^ 2 + q I x.val.fst ^ 2 :=
  augmentedNorm_sq (sumQ I K) x.val

instance [CompleteSpace K] : CompleteSpace (BanachSum I K) :=
  (completeSpace_congr (hilbertEquiv I K).isUniformEmbedding).mpr inferInstance

end
end YTheoryNIP.OmittedColumn
