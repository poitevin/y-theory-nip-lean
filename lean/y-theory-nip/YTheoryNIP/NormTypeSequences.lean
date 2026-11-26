import YTheoryNIP.BoundedNormTypes
import YTheoryNIP.WeakPairLimit

/-! Sequence approximations of bounded norm types and weak subsequences. -/

namespace YTheoryNIP.BoundedNormTypes

open Filter Set Topology NormFormula BanachUltrapower UltrapowerMaps
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace.SeparableSpace E]

omit [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E] in
private theorem dist_rawProfile_le (y x z : Ball E) :
    dist (rawProfile y x) (rawProfile y z) ≤ dist x z := by
  calc
    _ ≤ ‖(x.val+y.val)-(z.val+y.val)‖ := dist_norm_norm_le _ _
    _ = dist x z := by rw [← dist_eq_norm, dist_add_right]; rfl

/-- In a separable space each bounded norm type is a pointwise sequential
limit of profiles of actual points of the unit ball. -/
theorem exists_profile_sequence {p : Ball E → ℝ} (hp : p ∈ pointwiseTypes E) :
    ∃ y : ℕ → Ball E, Tendsto (fun n => rawProfile (y n)) atTop (𝓝 p) := by
  let d := TopologicalSpace.denseSeq (Ball E)
  let restrict (f : Ball E → ℝ) (n : ℕ) := f (d n)
  have hc : Continuous restrict := continuous_pi fun n => continuous_apply (d n)
  have hm := mem_closure_image hc.continuousAt hp
  rw [← Set.range_comp] at hm
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hm
  choose y hy using ha
  refine ⟨y,tendsto_pi_nhds.mpr fun x => ?_⟩
  have hd (k : ℕ) :
      Tendsto (fun n => rawProfile (y n) (d k)) atTop (𝓝 (p (d k))) := by
    refine (tendsto_pi_nhds.mp ht k).congr fun n => ?_
    exact (congrFun (hy n) k).symm
  obtain ⟨U,w,hw⟩ := realize_ultrapower hp
  have hpdist (x z : Ball E) : dist (p x) (p z) ≤ dist x z := by
    rw [← hw x, ← hw z]
    calc
      _ ≤ ‖(diagonal U x.val + w.val)-(diagonal U z.val + w.val)‖ :=
        dist_norm_norm_le _ _
      _ = dist x z := by
        rw [← dist_eq_norm, dist_add_right]
        exact (diagonalIsometry U).isometry.dist_eq x.val z.val
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hmem := TopologicalSpace.denseRange_denseSeq (Ball E) x
  obtain ⟨_,⟨k,rfl⟩,hnear⟩ := Metric.mem_closure_iff.mp hmem (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hd k) (ε/3) (by positivity)] with n hn
  have h1 := dist_rawProfile_le (y n) x (d k)
  have h2 := hpdist (d k) x
  rw [dist_comm (d k) x] at h2
  linarith [dist_triangle (rawProfile (y n) x) (rawProfile (y n) (d k)) (p x),
    dist_triangle (rawProfile (y n) (d k)) (p (d k)) (p x)]

end
end YTheoryNIP.BoundedNormTypes

namespace YTheoryNIP.WeakPairLimit

open Filter Set Topology
open scoped RealInnerProductSpace

/-- A bounded sequence in a separable real Hilbert space admits a
subsequence whose difference from its weak limit is weakly null. -/
theorem exists_weaklyNull_subsequence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (x : ℕ → H) {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧ WeaklyNull (fun n => x (φ n) - y) := by
  let f (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (x n))
  have hf (n : ℕ) : f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C := by
    change InnerProductSpace.toDual ℝ H (x n) ∈ Metric.closedBall 0 C
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx n
  obtain ⟨w,_,φ,hφ,ht⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (V := H) 0 C) hf
  let y := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w)
  refine ⟨y,φ,hφ,fun v => ?_⟩
  have hv := (WeakDual.eval_continuous v).tendsto w |>.comp ht
  have h : Tendsto (fun n => ⟪x (φ n), v⟫) atTop (𝓝 ⟪y,v⟫) := by
    simpa only [Function.comp_def, f, y, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply,
      WeakDual.toStrongDual_apply] using hv
  simpa only [inner_sub_left, sub_self] using h.sub_const ⟪y,v⟫

end YTheoryNIP.WeakPairLimit
