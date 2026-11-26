import YTheoryNIP.StepOneCoordinates
import YTheoryNIP.StepOneRecovery
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Signed pairs and their Hilbert distances in the analytic ultrapower. -/

namespace YTheoryNIP.StepOne

open CellGraph NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph Filter
open scoped RealInnerProductSpace

noncomputable section

variable {Ω : Type*} (U : Ultrafilter Ω)

abbrev ultraPair := signedPair (ultraRow U) (ultraColumn U)

/-- Signed pairs in the Hilbert ultrapower indexed by the order ultrapower. -/
def ultraEdges : Set (BanachUltrapower U HilbertSpace) :=
  {x | ∃ e : Cell (Index U), x = ultraPair U e ∨ x = -ultraPair U e}

theorem ultraEdges_nonempty : (ultraEdges U).Nonempty :=
  ⟨ultraPair U corner, corner, Or.inl rfl⟩

theorem ultraPair_inner (e f : Cell (Index U)) :
    ⟪ultraPair U e, ultraPair U f⟫ =
      ((if e.row = f.row then 1 else 0) + (if e.col = f.col then 1 else 0)) / (2 : ℝ) := by
  classical
  have h := orthonormal_iff_ite.mp (ultraCoordinates_orthonormal U)
  have hr := h (false, e.row) (false, f.row)
  have hc := h (true, e.col) (true, f.col)
  have hrc := h (false, e.row) (true, f.col)
  have hcr := h (true, e.col) (false, f.row)
  simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and,
    if_false] at hr hc hrc hcr
  simp only [signedPair, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, hr, hc, hrc, hcr, add_zero, zero_add]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  rw [hsq]
  ring

theorem ultraPair_norm (e : Cell (Index U)) : ‖ultraPair U e‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, ultraPair_inner]
  norm_num

theorem ultraPair_inner_le_half {e f : Cell (Index U)} (h : e ≠ f) :
    ⟪ultraPair U e, ultraPair U f⟫ ≤ 1 / 2 := by
  classical
  rw [ultraPair_inner]
  by_cases hr : e.row = f.row <;> by_cases hc : e.col = f.col
  · exact (h (Cell.ext hr hc)).elim
  all_goals simp [hr, hc]

theorem ultraPair_inner_nonneg (e f : Cell (Index U)) :
    0 ≤ ⟪ultraPair U e, ultraPair U f⟫ := by
  classical
  rw [ultraPair_inner]
  split_ifs <;> norm_num

theorem ultraPair_reflexive_incidence (e f : Cell (Index U)) :
    1 ≤ 2 * |⟪ultraPair U e, ultraPair U f⟫| ↔ e.row = f.row ∨ e.col = f.col := by
  classical
  rw [abs_of_nonneg (ultraPair_inner_nonneg U e f), ultraPair_inner]
  split_ifs <;> simp_all

theorem ultraEdges_separated {x y : BanachUltrapower U HilbertSpace}
    (hx : x ∈ ultraEdges U) (hy : y ∈ ultraEdges U) (hne : x ≠ y) :
    1 ≤ dist x y := by
  have hdist (a b : BanachUltrapower U HilbertSpace)
      (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hi : ⟪a, b⟫ ≤ 1 / 2) : 1 ≤ dist a b := by
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    rw [ha, hb] at h
    nlinarith [norm_nonneg (a - b)]
  obtain ⟨e, rfl | rfl⟩ := hx <;> obtain ⟨f, rfl | rfl⟩ := hy
  · exact hdist _ _ (ultraPair_norm U e) (ultraPair_norm U f)
      (ultraPair_inner_le_half U (fun h => hne (congrArg (ultraPair U) h)))
  · apply hdist _ _ (ultraPair_norm U e) (by rw [norm_neg, ultraPair_norm])
    rw [inner_neg_right]
    linarith [ultraPair_inner_nonneg U e f]
  · apply hdist _ _ (by rw [norm_neg, ultraPair_norm]) (ultraPair_norm U f)
    rw [inner_neg_left]
    linarith [ultraPair_inner_nonneg U e f]
  · apply hdist _ _ (by rw [norm_neg, ultraPair_norm]) (by rw [norm_neg, ultraPair_norm])
    rw [inner_neg_left, inner_neg_right, neg_neg]
    exact ultraPair_inner_le_half U (fun h => hne (congrArg (fun e => -ultraPair U e) h))

theorem ultraEdges_closed : IsClosed (ultraEdges U) :=
  Metric.isClosed_of_pairwise_le_dist zero_lt_one fun _ hx _ hy hne =>
    ultraEdges_separated U hx hy hne

theorem ultraCellCoordinate_eq_inner (x : BanachUltrapower U HilbertSpace) (e : Cell (Index U)) :
    ultraCellCoordinate U x e = Real.sqrt 2 * ⟪x, ultraPair U e⟫ := by
  unfold ultraPair signedPair ultraCellCoordinate
  rw [real_inner_smul_right, inner_add_right]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Squared distance to the candidate signed set as a function of its coordinate supremum. -/
theorem infDist_ultraEdges_sq (x : BanachUltrapower U HilbertSpace) :
    Metric.infDist x (ultraEdges U) ^ 2 =
      ‖x‖ ^ 2 + 1 - Real.sqrt 2 * (⨆ e : Cell (Index U), |ultraCellCoordinate U x e|) := by
  let Q := ⨆ e : Cell (Index U), |ultraCellCoordinate U x e|
  let d := Metric.infDist x (ultraEdges U)
  letI : Nonempty (Cell (Index U)) := ⟨corner⟩
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hbound : BddAbove (Set.range fun e : Cell (Index U) => |ultraCellCoordinate U x e|) := by
    refine ⟨Real.sqrt 2 * ‖x‖, Set.forall_mem_range.mpr fun e => ?_⟩
    rw [ultraCellCoordinate_eq_inner, abs_mul, abs_of_pos hs]
    have hi := abs_real_inner_le_norm x (ultraPair U e)
    rw [ultraPair_norm, mul_one] at hi
    exact mul_le_mul_of_nonneg_left hi hs.le
  have hle (e : Cell (Index U)) :
      Real.sqrt 2 * |ultraCellCoordinate U x e| = 2 * |⟪x, ultraPair U e⟫| := by
    rw [ultraCellCoordinate_eq_inner, abs_mul, abs_of_pos hs, ← mul_assoc]
    rw [← pow_two, hs₂]
  change d ^ 2 = ‖x‖ ^ 2 + 1 - Real.sqrt 2 * Q
  apply le_antisymm
  · have hh (y : BanachUltrapower U HilbertSpace) (hy : y ∈ ultraEdges U) :
        d ^ 2 ≤ ‖x - y‖ ^ 2 :=
      (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr
        (dist_eq_norm x y ▸ Metric.infDist_le_dist_of_mem hy)
    have hQ : Q ≤ (‖x‖ ^ 2 + 1 - d ^ 2) / Real.sqrt 2 := by
      apply ciSup_le
      intro e
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm _ (Real.sqrt 2), hle]
      have h₁ := hh (ultraPair U e) ⟨e, Or.inl rfl⟩
      have h₂ := hh (-ultraPair U e) ⟨e, Or.inr rfl⟩
      rw [norm_sub_sq_real, ultraPair_norm] at h₁
      rw [norm_sub_sq_real, norm_neg, ultraPair_norm, inner_neg_right] at h₂
      rcases le_or_gt 0 (⟪x, ultraPair U e⟫) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have := (le_div_iff₀ hs).mp hQ
    linarith
  · by_contra! h
    have hpos : 0 ≤ ‖x‖ ^ 2 + 1 - Real.sqrt 2 * Q :=
      (sq_nonneg d).trans h.le
    have hm : Real.sqrt (‖x‖ ^ 2 + 1 - Real.sqrt 2 * Q) ≤ d := by
      apply (Metric.le_infDist (ultraEdges_nonempty U)).mpr
      rintro _ ⟨e, rfl | rfl⟩
      all_goals
        rw [dist_eq_norm, ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _), Real.sq_sqrt hpos,
          norm_sub_sq_real]
        have he := hle e
        have hq := mul_le_mul_of_nonneg_left (le_ciSup hbound e) hs.le
        rw [he] at hq
      · rw [ultraPair_norm]
        linarith [le_abs_self (⟪x, ultraPair U e⟫)]
      · rw [norm_neg, ultraPair_norm, inner_neg_right]
        linarith [neg_le_abs (⟪x, ultraPair U e⟫)]
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) Metric.infDist_nonneg).mpr hm
    rw [Real.sq_sqrt hpos] at hh
    exact h.not_ge hh

end
end YTheoryNIP.StepOne
