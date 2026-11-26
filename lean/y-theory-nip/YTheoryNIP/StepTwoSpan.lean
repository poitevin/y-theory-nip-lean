import YTheoryNIP.StepTwoDistance
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The closed coordinate span and its Hilbert complement in the source image. -/

namespace YTheoryNIP.StepTwo

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula StepOne
open NormFormula NormFormula.HalfGraph Filter
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {Ω M : Type} (U : Ultrafilter Ω) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] (f : ContinuousLogic.ElementaryEmbedding (banachModel M) (analyticPowerPre U))
    (hM : Theory.Models theoryY (banachModel M))

local notation "V" => BanachUltrapower U HilbertSpace
local notation "S" => sourceImage U f
local notation "J" => indexSet U f hM

omit [CompleteSpace M] in
include hM in
/-- The given embedding takes the intrinsic Hilbert norm to the analytic Hilbert norm. -/
theorem norm_hilbertEmbedding (x : M) :
    ‖hilbertEmbedding U f x‖ = recover .hilbert x := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  let R : ℚ≥0 := (n : ℚ≥0) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : ‖x‖ ≤ (R : ℝ) := by
    have hr : (R : ℝ) = (n : ℝ) + 1 := by simp [R]
    rw [hr]
    linarith
  let b : RationalNormBall M R := ⟨x, hx⟩
  have he := quantities_along_elementary f R b
  have ha := (analytic_h_q U R hR (f R b)).1
  change ‖ultraToHilbert U (linearIsometryOfBallEmbedding f.toEmbedding b.val)‖ = recover .hilbert b.val
  rw [linearIsometryOfBallEmbedding_on_ball, ← ha, he.1]
  exact (recover_eq_ball .hilbert hM hR b).symm

def sourceHilbertEmbedding : H hM →ₗᵢ[ℝ] V where
  toFun x := hilbertEmbedding U f x.val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  norm_map' x := norm_hilbertEmbedding U f hM x.val

omit [CompleteSpace M] in
theorem hilbertEmbedding_injective : Function.Injective (hilbertEmbedding U f) :=
  (ultraToHilbert_bijective U).1.comp (linearIsometryOfBallEmbedding f.toEmbedding).injective

include hM in
theorem isClosed_sourceImage : IsClosed (S : Set V) := by
  have he : Set.range (sourceHilbertEmbedding U f hM) = (S : Set V) := by
    ext z
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x⟩, hx⟩⟩
  rw [← he]
  exact (sourceHilbertEmbedding U f hM).isometry.isUniformInducing.isComplete_range.isClosed

/-- The inverse identification between the Hilbert image and the original source carrier. -/
def fromImage : S ≃ₗ[ℝ] M :=
  (LinearEquiv.ofInjective (hilbertEmbedding U f).toLinearMap
    (hilbertEmbedding_injective U f)).symm

omit [CompleteSpace M] in
@[simp] theorem hilbertEmbedding_fromImage (x : S) :
    hilbertEmbedding U f (fromImage U f x) = x.val := by
  exact congrArg Subtype.val ((fromImage U f).symm_apply_apply x)

omit [CompleteSpace M] in
include hM in
theorem recover_h_fromImage (x : S) :
    recover .hilbert (fromImage U f x) = ‖(x : V)‖ := by
  rw [← norm_hilbertEmbedding U f hM, hilbertEmbedding_fromImage]

abbrev Rows := {i : Index U // i ∈ J}
abbrev Columns := {j : Index U // j ∈ J ∧ ⊥ < j}
abbrev Pairs := {e : CellGraph.Cell (Index U) // e.row ∈ J ∧ e.col ∈ J}

def coordinates : Rows U f hM ⊕ Columns U f hM → V :=
  Sum.elim (fun i => ultraRow U i.val) (fun j => ultraColumn U j.val)

theorem coordinates_orthonormal : Orthonormal ℝ (coordinates U f hM) := by
  let g : Rows U f hM ⊕ Columns U f hM → Bool × Index U :=
    Sum.elim (fun i => (false, i.val)) (fun j => (true, j.val))
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd h))
    · exact Bool.noConfusion (congrArg Prod.fst h)
    · exact Bool.noConfusion (congrArg Prod.fst h)
    · exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd h))
  have he : (fun p : Bool × Index U => ultraCoordinate U p.1 p.2) ∘ g =
      coordinates U f hM := by
    funext i
    cases i <;> rfl
  rw [← he]
  exact (ultraCoordinates_orthonormal U).comp g hg

/-- The paper's closed Hilbert span, taken in the ambient Hilbert ultrapower. -/
def coordinateSpan : Submodule ℝ V :=
  (Submodule.span ℝ (Set.range (coordinates U f hM))).topologicalClosure

theorem coordinateSpan_closed : IsClosed (coordinateSpan U f hM : Set V) :=
  Submodule.isClosed_topologicalClosure _

instance coordinateSpan_complete : CompleteSpace (coordinateSpan U f hM) :=
  (coordinateSpan_closed U f hM).completeSpace_coe

theorem coordinate_mem_span (i : Rows U f hM ⊕ Columns U f hM) :
    coordinates U f hM i ∈ coordinateSpan U f hM :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

variable [TopologicalSpace.SeparableSpace M]

theorem coordinateSpan_le_image : coordinateSpan U f hM ≤ S := by
  obtain ⟨_, _, _, _, _, _, _, hr, hc⟩ := stepOne U f hM
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨i | j, rfl⟩
    · exact hr i.val i.property
    · exact hc j.val j.property.1 j.property.2
  · exact isClosed_sourceImage U f hM

omit [TopologicalSpace.SeparableSpace M] in
theorem pair_mem_coordinateSpan (e : Pairs U f hM) :
    ultraPair U e.val ∈ coordinateSpan U f hM := by
  apply (coordinateSpan U f hM).smul_mem
  apply (coordinateSpan U f hM).add_mem
  · exact coordinate_mem_span U f hM (.inl ⟨e.val.row, e.property.1⟩)
  · exact coordinate_mem_span U f hM
      (.inr ⟨e.val.col, e.property.2, bot_lt_of_lt e.val.row_lt_col⟩)

omit [TopologicalSpace.SeparableSpace M] in
theorem signedEdge_mem_coordinateSpan (e : Edge (sourceModel hM)) :
    hilbertEmbedding U f (e.val : RationalNormBall M 2).val ∈ coordinateSpan U f hM := by
  have he := Set.mem_range_self (f := fun x : Edge (sourceModel hM) =>
    hilbertEmbedding U f (x.val : RationalNormBall M 2).val) e
  rw [signedEdge_image U f hM] at he
  obtain ⟨p, hi, hj, hp | hp⟩ := he
  · rw [hp]
    exact pair_mem_coordinateSpan U f hM ⟨p, hi, hj⟩
  · rw [hp]
    exact (coordinateSpan U f hM).neg_mem (pair_mem_coordinateSpan U f hM ⟨p, hi, hj⟩)

/-- The orthogonal complement inside the Hilbert image of the source. -/
def complement : Submodule ℝ V := (coordinateSpan U f hM)ᗮ ⊓ S

omit [TopologicalSpace.SeparableSpace M] in
theorem complement_closed : IsClosed (complement U f hM : Set V) :=
  (coordinateSpan U f hM).isClosed_orthogonal.inter (isClosed_sourceImage U f hM)

instance complement_complete : CompleteSpace (complement U f hM) :=
  (complement_closed U f hM).completeSpace_coe

/-- Every source-image vector is a sum of its projection and a vector in the complement. -/
theorem exists_split (x : S) :
    ∃ (a : coordinateSpan U f hM) (k : complement U f hM), a.val + k.val = x.val := by
  let A := coordinateSpan U f hM
  letI : CompleteSpace A := (coordinateSpan_closed U f hM).completeSpace_coe
  obtain ⟨a, ha, k, hk, h⟩ := A.exists_add_mem_mem_orthogonal x.val
  exact ⟨⟨a, ha⟩, ⟨k, hk, by
    have he : k = x.val - a := by
      rw [h]
      abel
    rw [he]
    exact (sourceImage U f).sub_mem x.property (coordinateSpan_le_image U f hM ha)⟩, h.symm⟩

omit [TopologicalSpace.SeparableSpace M] in
theorem recover_q_eq_coordinate_sup (x : M) :
    recover .seminorm x =
      ⨆ e : Pairs U f hM, |ultraCellCoordinate U (hilbertEmbedding U f x) e.val| := by
  rw [recover_q_eq_innerSup hM x]
  let v := hilbertEmbedding U f x
  let d (e : Edge (sourceModel hM)) := |⟪(⟨x⟩ : H hM), edgeVector hM e⟫|
  have hb : BddAbove (Set.range d) := by
    refine ⟨‖(⟨x⟩ : H hM)‖, Set.forall_mem_range.mpr fun e => ?_⟩
    simpa [d, edgeVector_norm] using abs_real_inner_le_norm (⟨x⟩ : H hM) (edgeVector hM e)
  have he (e : Edge (sourceModel hM)) : d e =
      |⟪v, hilbertEmbedding U f (e.val : RationalNormBall M 2).val⟫| := by
    exact congrArg abs ((sourceHilbertEmbedding U f hM).inner_map_map _ _).symm
  have hp (p : CellGraph.Cell (Index U)) :
      |ultraCellCoordinate U v p| = Real.sqrt 2 * |⟪v, ultraPair U p⟫| := by
    rw [ultraCellCoordinate_eq_inner, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hr : Set.range (fun e => Real.sqrt 2 * d e) =
      Set.range (fun p : Pairs U f hM => |ultraCellCoordinate U v p.val|) := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      have hm := Set.mem_range_self (f := fun z : Edge (sourceModel hM) =>
        hilbertEmbedding U f (z.val : RationalNormBall M 2).val) e
      rw [signedEdge_image U f hM] at hm
      obtain ⟨p, hi, hj, h | h⟩ := hm
      · exact ⟨⟨p, hi, hj⟩, by dsimp only; rw [hp, he, h]⟩
      · exact ⟨⟨p, hi, hj⟩, by dsimp only; rw [hp, he, h, inner_neg_right, abs_neg]⟩
    · rintro ⟨p, rfl⟩
      have hm : ultraPair U p.val ∈ signedPairsOver (ultraRow U) (ultraColumn U) J :=
        ⟨p.val, p.property.1, p.property.2, Or.inl rfl⟩
      rw [← signedEdge_image U f hM] at hm
      obtain ⟨e, h⟩ := hm
      change hilbertEmbedding U f (e.val : RationalNormBall M 2).val = _ at h
      exact ⟨e, by dsimp only; rw [he, h, hp]⟩
  change Real.sqrt 2 * (⨆ e, d e) = _
  rw [show Real.sqrt 2 * (⨆ e, d e) = ⨆ e, Real.sqrt 2 * d e from
    (OrderIso.mulLeft₀ _ (by positivity : 0 < Real.sqrt 2)).map_ciSup hb]
  exact congrArg sSup hr

omit [TopologicalSpace.SeparableSpace M] in
theorem q_add_complement (a : S) (k : complement U f hM) :
    recover .seminorm (fromImage U f (a + ⟨k.val, k.property.2⟩)) =
      recover .seminorm (fromImage U f a) := by
  simp only [recover_q_eq_coordinate_sup U f hM, hilbertEmbedding_fromImage]
  congr 1
  funext e
  rw [ultraCellCoordinate_eq_inner, ultraCellCoordinate_eq_inner]
  change |Real.sqrt 2 * ⟪a.val + k.val, ultraPair U e.val⟫| =
    |Real.sqrt 2 * ⟪a.val, ultraPair U e.val⟫|
  have hz := ((coordinateSpan U f hM).mem_orthogonal' k.val).mp k.property.1
    _ (pair_mem_coordinateSpan U f hM e)
  rw [inner_add_left, hz, add_zero]

/-- The Banach norm square on the orthogonal decomposition. -/
theorem norm_split_sq (a : coordinateSpan U f hM) (k : complement U f hM) :
    ‖fromImage U f (⟨a.val, coordinateSpan_le_image U f hM a.property⟩ +
      ⟨k.val, k.property.2⟩)‖ ^ 2 =
    ‖a‖ ^ 2 + recover .seminorm (fromImage U f
      ⟨a.val, coordinateSpan_le_image U f hM a.property⟩) ^ 2 + ‖k‖ ^ 2 := by
  rw [recover_decomposition hM, q_add_complement U f hM, recover_h_fromImage U f hM]
  change ‖a.val + k.val‖ ^ 2 + _ = _
  have hz := ((coordinateSpan U f hM).mem_orthogonal k.val).mp k.property.1 a.val a.property
  rw [norm_add_sq_real, hz]
  let q := recover .seminorm (fromImage U f
    ⟨a.val, coordinateSpan_le_image U f hM a.property⟩)
  change ‖a.val‖ ^ 2 + 2 * 0 + ‖k.val‖ ^ 2 + q ^ 2 =
    ‖a.val‖ ^ 2 + q ^ 2 + ‖k.val‖ ^ 2
  ring

end
end YTheoryNIP.StepTwo
