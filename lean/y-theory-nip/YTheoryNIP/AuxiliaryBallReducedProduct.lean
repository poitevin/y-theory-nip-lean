import YTheoryNIP.AuxiliaryBallMetric
import ContinuousLogic.Los

/-! Compatibility of the interpreted ball carriers with completed reduced products. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic Filter Set
open scoped NNReal Topology

noncomputable section

universe u v

variable {Ω : Type v} (U : Ultrafilter Ω)
  (M : Ω → Prestructure.{0,0,0,u} language)

abbrev auxiliaryProduct := (ReducedProduct.completedReducedProduct U M).toPrestructure

abbrev representativeClass (R : ℚ≥0) :=
  (ReducedProduct.rawPrestructure U M).toCompletedCarrier (some R)

theorem tendsto_rawExcess (R : ℚ≥0) (x : (i : Ω) → (M i).Carrier (some R)) :
    Tendsto (fun i => rawExcess (M i) R (x i)) U
      (𝓝 (rawExcess (auxiliaryProduct U M) R (representativeClass U M R x))) := by
  have hlos := ReducedProduct.formula_realize_completed U M (normFormula R) (fun _ => x)
  change (normFormula R).realize (auxiliaryProduct U M) (fun _ => representativeClass U M R x) =
    TruthValue.ultralimit U (fun i => (normFormula R).realize (M i) (fun _ => x i)) at hlos
  have h : Tendsto (fun i => ((normFormula R).realize (M i) (fun _ => x i) : ℝ)) U
      (𝓝 ((normFormula R).realize (auxiliaryProduct U M)
        (fun _ => representativeClass U M R x) : ℝ)) := by
    rw [hlos]
    exact continuous_subtype_val.continuousAt.tendsto.comp (Ultralimit.tendsto_along _ _)
  unfold rawExcess
  exact tendsto_const_nhds.max ((h.const_mul (normScale R)).sub tendsto_const_nhds)

private theorem tendsto_representative_dist (R : ℚ≥0)
    (x y : (i : Ω) → (M i).Carrier (some R)) :
    Tendsto (fun i => dist (x i) (y i)) U
      (𝓝 (dist (representativeClass U M R x) (representativeClass U M R y))) := by
  rw [((ReducedProduct.rawPrestructure U M).toCompletedCarrier_isometry (some R)).dist_eq]
  simpa only [coe_nndist] using
    (continuous_subtype_val.continuousAt.tendsto.comp
      (ReducedProduct.tendsto_coordinateNNDist U M (some R) x y))

/-- Exact interpreted-ball representatives give points of the interpreted
ball in the completed auxiliary ultraproduct. -/
def modelBallClass (R : ℚ≥0) (x : (i : Ω) → ModelBall (M i) R) :
    ModelBall (auxiliaryProduct U M) R :=
  ⟨representativeClass U M R (fun i => (x i).val), by
    have h := tendsto_rawExcess U M R (fun i => (x i).val)
    simp only [(fun i => (x i).property)] at h
    exact tendsto_nhds_unique h tendsto_const_nhds⟩

/-- The zero set in the completed auxiliary product is the Hilbert-metric
closure of the classes of factorwise zero-set representatives. -/
theorem denseRange_modelBallClass (R : ℚ≥0)
    (hM : ∀ i, Theory.Models theory (M i)) [∀ i, CompleteSpace ((M i).Carrier (some R))] :
    DenseRange (modelBallClass U M R) := by
  classical
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  let N := auxiliaryProduct U M
  obtain ⟨δ,hδ,hmod⟩ := Metric.continuousAt_iff.mp
    (rawExcess_continuous N R).continuousAt (ε/4) (by positivity)
  have hδ' : 0 < min (ε/4) δ := lt_min (by positivity) hδ
  have hdense := (ReducedProduct.rawPrestructure U M).denseRange_toCompletedCarrier (some R)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (hdense z.val) _ hδ'
  have hclose : dist (representativeClass U M R x) z.val < δ :=
    (dist_comm _ _).trans_lt (hx.trans_le (min_le_right _ _))
  have hex := hmod hclose
  rw [z.property,Real.dist_eq,sub_zero,
    abs_of_nonneg (rawExcess_nonneg N R _)] at hex
  choose y hy hxy using fun i => exists_radial_witness (M i) (hM i) R (x i)
    (lt_add_of_pos_right (rawExcess (M i) R (x i)) (show 0 < ε/4 by positivity))
  let b (i : Ω) : ModelBall (M i) R := ⟨y i,hy i⟩
  refine ⟨modelBallClass U M R b,Set.mem_range_self _,?_⟩
  have hdist : dist (representativeClass U M R x) (representativeClass U M R y) ≤
      rawExcess N R (representativeClass U M R x) + ε/4 :=
    le_of_tendsto_of_tendsto' (tendsto_representative_dist U M R x y)
      ((tendsto_rawExcess U M R x).add_const (ε/4)) (fun i => (hxy i).le)
  change dist z.val (representativeClass U M R y) < ε
  exact (dist_triangle _ (representativeClass U M R x) _).trans_lt
    (by linarith [hx.trans_le (min_le_left (ε/4) δ)])

/-- The augmented metric on the classes of exact representatives is the
ultralimit of the factor augmented metrics. -/
theorem tendsto_modelBallClass_augmentedDist (R : ℚ≥0)
    (x y : (i : Ω) → ModelBall (M i) R) :
    Tendsto (fun i => augmentedDist (M i) R (x i).val (y i).val) U
      (𝓝 (augmentedDist (auxiliaryProduct U M) R
        (modelBallClass U M R x).val (modelBallClass U M R y).val)) := by
  let a : (ReducedProduct.rawPrestructure U M).Assignment
      (HContext (fun _ : Fin 2 => R)) := ![fun i => (x i).val,fun i => (y i).val]
  let f := augmentedDistFormula R
  have h := ReducedProduct.formula_realize_completed U M f a
  have ht : Tendsto (fun i => (f.realize (M i)
      (ReducedProduct.coordinateAssignment U M a i) : ℝ)) U
      (𝓝 (f.realize (auxiliaryProduct U M)
        ((ReducedProduct.rawPrestructure U M).completionEmbedding.mapAssignment a) : ℝ)) := by
    rw [h]
    exact continuous_subtype_val.continuousAt.tendsto.comp (Ultralimit.tendsto_along _ _)
  have hsource (i : Ω) : ReducedProduct.coordinateAssignment U M a i =
      (![ (x i).val,(y i).val] : (M i).Assignment (HContext (fun _ : Fin 2 => R))) := by
    funext j
    fin_cases j <;> rfl
  have htarget : (ReducedProduct.rawPrestructure U M).completionEmbedding.mapAssignment a =
      (![ (modelBallClass U M R x).val,(modelBallClass U M R y).val] :
        (auxiliaryProduct U M).Assignment (HContext (fun _ : Fin 2 => R))) := by
    funext j
    fin_cases j <;> rfl
  simp only [hsource,htarget] at ht
  exact ht.const_mul (normScale (R+R))

/-- Exact subball representatives are dense for the augmented metric as
well as the original Hilbert metric. -/
theorem denseRange_modelBallClass_augmented (R : ℚ≥0)
    (hM : ∀ i, Theory.Models theory (M i)) [∀ i, CompleteSpace ((M i).Carrier (some R))]
    (hN : Theory.Models theory (auxiliaryProduct U M)) :
    @DenseRange _ (modelBallMetric (auxiliaryProduct U M) hN R).toUniformSpace.toTopologicalSpace _
      (modelBallClass U M R) := by
  have hnear (z : ModelBall (auxiliaryProduct U M) R) (η : ℝ) (hη : 0 < η) :
      ∃ a : (i : Ω) → ModelBall (M i) R,
        dist z.val (modelBallClass U M R a).val < η := by
    have h := denseRange_modelBallClass U M R hM z
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp h η hη
    exact ⟨a,ha⟩
  intro z
  apply (@Metric.mem_closure_iff _ (modelBallMetric (auxiliaryProduct U M) hN R) _ _).mpr
  intro ε hε
  have hs : 0 < Real.sqrt 3 := by positivity
  obtain ⟨x,hx⟩ := hnear z (ε / Real.sqrt 3) (div_pos hε hs)
  refine ⟨modelBallClass U M R x,Set.mem_range_self _,?_⟩
  change augmentedDist (auxiliaryProduct U M) R z.val (modelBallClass U M R x).val < ε
  exact (augmentedDist_comparison _ hN _ _ _).2.trans_lt (by
    rw [mul_comm (Real.sqrt 3), ← lt_div_iff₀ hs]
    exact hx)

end
end YTheoryNIP.AuxiliaryLanguage
