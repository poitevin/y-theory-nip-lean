import YTheoryNIP.SignedQuotient
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The Hilbert distance formula in Lemma 3.2 on the concrete space. -/

namespace YTheoryNIP.ConcreteEdgeDistance

open NormFormula.HalfGraph SignedQuotient CellGraph Set
open scoped RealInnerProductSpace Classical

noncomputable section

private theorem inner_basis_right (u : RealL2) (i : ℕ) :
    ⟪u, basisVector i⟫ = u i := by
  rw [show basisVector i = lp.single 2 i 1 from rfl, lp.inner_single_right]
  change 1 * u i = u i
  rw [one_mul]

theorem inner_pairVector_right (x : HilbertSpace) (p : Cell ℕ) :
    ⟪x, (pairVector p).toHilbert⟫ = (x.fst p.row + x.snd p.col) / Real.sqrt 2 := by
  change ⟪x, (1 / Real.sqrt 2 : ℝ) • (xVector p.row + yVector p.col)⟫ = _
  rw [real_inner_smul_right, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd,
    xVector_fst, xVector_snd, yVector_fst, yVector_snd, add_zero, zero_add, inner_basis_right]
  ring

private theorem two_div_sqrt_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  rw [div_eq_iff (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne',
    Real.mul_self_sqrt (by norm_num)]

/-- The Hilbert image of the signed pair vectors. -/
def edges : Set HilbertSpace := range (fun e : SignedVector => e.val.toHilbert)

theorem edges_nonempty : edges.Nonempty :=
  ⟨(pairVector ⟨0, 1, by norm_num⟩).toHilbert, ⟨⟨_, _, Or.inl rfl⟩, rfl⟩⟩

private theorem norm_edge (e : SignedVector) : ‖e.val.toHilbert‖ = 1 := by
  obtain ⟨p, h | h⟩ := e.property <;> simp [h, norm_pairVector]

theorem signed_separated (e f : SignedVector) (hne : e.val.toHilbert ≠ f.val.toHilbert) :
    1 ≤ dist e.val.toHilbert f.val.toHilbert := by
  rw [dist_eq_norm]
  by_cases hclass : (Quotient.mk signSetoid e : SignClass) = Quotient.mk signSetoid f
  · have h := Quotient.exact hclass
    change e.val = f.val ∨ e.val = -f.val at h
    rcases h with h | h
    · exact (hne (congrArg Y.toHilbert h)).elim
    · have hneg : e.val.toHilbert = -f.val.toHilbert := by simp [h]
      have heq : -f.val.toHilbert - f.val.toHilbert = -(2 : ℝ) • f.val.toHilbert := by
        module
      rw [hneg, heq, norm_smul, norm_edge, Real.norm_eq_abs]
      norm_num
  · have h := (delta_eq_one_iff _ _).mpr hclass
    rw [delta_mk] at h
    rw [← h]
    exact (min_le_right _ _).trans (min_le_left _ _)

theorem edges_closed : IsClosed edges := by
  apply Metric.isClosed_of_pairwise_le_dist zero_lt_one
  rintro _ ⟨e, rfl⟩ _ ⟨f, rfl⟩ hef
  exact signed_separated e f hef

private theorem coordinate_le (x : HilbertSpace) (p : Cell ℕ) :
    |x.fst p.row + x.snd p.col| ≤ qSeminorm x :=
  pairSeminorm_le_qSeminorm ⟨(p.row, p.col), p.row_lt_col⟩ x

private theorem inner_le_q (x : HilbertSpace) (e : SignedVector) :
    2 * ⟪x, e.val.toHilbert⟫ ≤ Real.sqrt 2 * qSeminorm x := by
  have hs := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  obtain ⟨p, hp | hp⟩ := e.property
  · rw [hp, inner_pairVector_right, ← mul_div_assoc, mul_comm (2 : ℝ), mul_div_assoc,
      two_div_sqrt_two]
    simpa only [mul_comm (qSeminorm x)] using
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (coordinate_le x p)) hs.le
  · rw [hp, Y.toHilbert_neg, inner_neg_right, inner_pairVector_right,
      ← neg_div, ← mul_div_assoc, mul_comm (2 : ℝ), mul_div_assoc, two_div_sqrt_two]
    simpa only [mul_comm (qSeminorm x)] using
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (coordinate_le x p)) hs.le

private theorem exists_edge_inner_gt (x : HilbertSpace) {a : ℝ} (ha : a < qSeminorm x) :
    ∃ e : SignedVector, Real.sqrt 2 * a < 2 * ⟪x, e.val.toHilbert⟫ := by
  rw [qSeminorm_apply] at ha
  obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup ha
  let c : Cell ℕ := ⟨p.val.1, p.val.2, p.property⟩
  have hh : a < |x.fst c.row + x.snd c.col| := hp
  have hs := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  by_cases h : 0 ≤ x.fst c.row + x.snd c.col
  · refine ⟨⟨pairVector c, c, Or.inl rfl⟩, ?_⟩
    change Real.sqrt 2 * a < 2 * ⟪x, (pairVector c).toHilbert⟫
    rw [inner_pairVector_right, ← mul_div_assoc, mul_comm (2 : ℝ), mul_div_assoc, two_div_sqrt_two]
    rw [abs_of_nonneg h] at hh
    rw [mul_comm (Real.sqrt 2) a]
    exact mul_lt_mul_of_pos_right hh hs
  · refine ⟨⟨-pairVector c, c, Or.inr rfl⟩, ?_⟩
    change Real.sqrt 2 * a < 2 * ⟪x, (-pairVector c).toHilbert⟫
    rw [Y.toHilbert_neg, inner_neg_right, inner_pairVector_right,
      ← neg_div, ← mul_div_assoc, mul_comm (2 : ℝ), mul_div_assoc, two_div_sqrt_two]
    rw [abs_of_neg (lt_of_not_ge h)] at hh
    rw [mul_comm (Real.sqrt 2) a]
    exact mul_lt_mul_of_pos_right hh hs

/-- The square-root expression from equation (13). -/
def edgeDistance (x : HilbertSpace) : ℝ :=
  Real.sqrt (max 0 (‖x‖ ^ 2 + 1 - Real.sqrt 2 * qSeminorm x))

theorem radicand_ge_sq (x : HilbertSpace) :
    (‖x‖ - 1) ^ 2 ≤ ‖x‖ ^ 2 + 1 - Real.sqrt 2 * qSeminorm x := by
  have h := mul_le_mul_of_nonneg_left (qSeminorm_le_sqrtTwo_mul_norm x)
    (Real.sqrt_nonneg 2)
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  nlinarith

theorem infDist_edges (x : HilbertSpace) : Metric.infDist x edges = edgeDistance x := by
  let b := ‖x‖ ^ 2 + 1 - Real.sqrt 2 * qSeminorm x
  have hb : 0 ≤ b := (sq_nonneg _).trans (radicand_ge_sq x)
  have hd : edgeDistance x = Real.sqrt b := by
    rw [edgeDistance, max_eq_right hb]
  rw [hd]
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    let a := (‖x‖ ^ 2 + 1 - (Metric.infDist x edges) ^ 2) / Real.sqrt 2
    have hs := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    have hsq : b < (Metric.infDist x edges) ^ 2 := by
      calc
        b = (Real.sqrt b) ^ 2 := (Real.sq_sqrt hb).symm
        _ < _ := (sq_lt_sq₀ (Real.sqrt_nonneg _) Metric.infDist_nonneg).mpr h
    have ha : a < qSeminorm x := by
      dsimp only [a]
      apply (div_lt_iff₀ hs).mpr
      dsimp only [b] at hsq
      nlinarith
    obtain ⟨e, he⟩ := exists_edge_inner_gt x ha
    have hsquare : ‖x - e.val.toHilbert‖ ^ 2 < (Metric.infDist x edges) ^ 2 := by
      rw [norm_sub_sq_real, norm_edge]
      dsimp only [a] at he
      rw [mul_div_cancel₀ _ hs.ne'] at he
      linarith
    have hf := Metric.infDist_le_dist_of_mem (x := x) (s := edges) ⟨e, rfl⟩
    rw [dist_eq_norm] at hf
    exact (not_lt_of_ge hf) ((sq_lt_sq₀ (norm_nonneg _) Metric.infDist_nonneg).mp hsquare)
  · rw [Metric.le_infDist edges_nonempty]
    rintro _ ⟨e, rfl⟩
    rw [dist_eq_norm, ← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _),
      Real.sq_sqrt hb, norm_sub_sq_real, norm_edge]
    dsimp only [b]
    linarith [inner_le_q x e]

theorem edgeDistance_eq_zero_iff (x : HilbertSpace) :
    edgeDistance x = 0 ↔ x ∈ edges := by
  rw [← infDist_edges]
  exact (edges_closed.mem_iff_infDist_zero edges_nonempty).symm

theorem distance_lipschitz (x y : HilbertSpace) :
    |edgeDistance x - edgeDistance y| ≤ dist x y := by
  rw [← infDist_edges, ← infDist_edges]
  simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt edges).dist_le_mul x y

theorem exists_signed_nearest_approx (x : HilbertSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : SignedVector, |dist x e.val.toHilbert - edgeDistance x| < ε := by
  rw [← infDist_edges]
  have h : Metric.infDist x edges < Metric.infDist x edges + ε := by linarith
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := (Metric.infDist_lt_iff edges_nonempty).mp h
  refine ⟨e, ?_⟩
  have hlo := Metric.infDist_le_dist_of_mem (x := x) (s := edges) ⟨e, rfl⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end
end YTheoryNIP.ConcreteEdgeDistance
