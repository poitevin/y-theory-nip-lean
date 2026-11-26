import YTheoryNIP.BoundedNormTypes
import YTheoryNIP.CountableIndexExtension
import YTheoryNIP.AutomorphismAlgebra

/-! A separable Banach envelope for the bounded norm types over a scattered index order. -/

namespace YTheoryNIP.NormTypeEnvelope

open NormFormula OmittedColumn HilbertCoordinates
open BoundedNormTypes ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open ElementaryCoordinateEmbedding EmbeddingNormalForm CountableIndexExtension OrderPresentation
open scoped NNReal

noncomputable section

private theorem coordinate_comp {I J T : Type}
    [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J] [LinearOrder T] [OrderBot T]
    (f : ElementaryOrderMap I J) (g : ElementaryOrderMap J T) (k : ElementaryOrderMap I T)
    (h : ∀ i, g (f i) = k i) (z : Space I) :
    coordinateMap g (coordinateMap f z) = coordinateMap k z := by
  let A := (coordinateMap g).comp (coordinateMap f)
  let B := coordinateMap k
  change A z = B z
  apply isClosed_property (AutomorphismGroup.coordinateAxes_dense (I := I)).denseRange_val
    (isClosed_eq A.continuous B.continuous) ?_ z
  intro x
  have he : Submodule.span ℝ (Set.range (Sum.elim (row : I → Space I) col)) ≤
      (A.toLinearMap - B.toLinearMap).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply sub_eq_zero.mpr
    rcases i with i | j
    · change coordinateMap g (coordinateMap f (row i)) = coordinateMap k (row i)
      rw [coordinateMap_row, coordinateMap_row,coordinateMap_row,h]
    · change coordinateMap g (coordinateMap f (col j)) = coordinateMap k (col j)
      rw [coordinateMap_col,coordinateMap_col,coordinateMap_col]
      exact congrArg col (Subtype.ext (h j.val))
  exact sub_eq_zero.mp (he x.property)

private def complementEmbedding {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K']
    [TopologicalSpace.SeparableSpace K'] (v : K →ₗᵢ[ℝ] K') :
    (↥(v.toLinearMap.rangeᗮ : Submodule ℝ K')) →ₗᵢ[ℝ] L2 ℕ := by
  let W : Submodule ℝ K' := v.toLinearMap.rangeᗮ
  let hc : CompleteSpace W := (Submodule.isClosed_orthogonal v.toLinearMap.range).completeSpace_coe
  let hs : TopologicalSpace.SeparableSpace W := Topology.IsEmbedding.subtypeVal.separableSpace
  exact @separableIsometry W _ _ hc hs

private def hilbertExtension {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K] [CompleteSpace K']
    [TopologicalSpace.SeparableSpace K'] (v : K →ₗᵢ[ℝ] K') :
    K' →ₗᵢ[ℝ] WithLp 2 (K × L2 ℕ) :=
  (LinearIsometry.id.withLpProdMap 2 (complementEmbedding v)).comp
    (hilbertSplit v).symm.toLinearIsometry

private theorem hilbertExtension_comp {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K] [CompleteSpace K']
    [TopologicalSpace.SeparableSpace K'] (v : K →ₗᵢ[ℝ] K') (k : K) :
    hilbertExtension v (v k) = WithLp.toLp 2 (k,0) := by
  unfold hilbertExtension
  rw [← hilbertSplit_zero v k]
  change ((LinearIsometry.id : K →ₗᵢ[ℝ] K).withLpProdMap 2 (complementEmbedding v))
    ((hilbertSplit v).symm (hilbertSplit v (WithLp.toLp 2 (k,0)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply WithLp.ofLp_injective 2
  exact Prod.ext rfl ((complementEmbedding v).map_zero)

variable (P : Classification.Presentation)

private abbrev H := WithLp 2 (P.Hilbert × L2 ℕ)
private abbrev Z := BanachSum (Envelope P.Index) (H P)

private def envelopePresentation [Countable (LowerSet (IndexBlocks.NoninitialBlocks P.Index))] :
    Classification.Presentation where
  Index := Envelope P.Index
  order := inferInstance
  countable := inferInstanceAs (Countable (ℕ ⊕ ((LowerSet (IndexBlocks.NoninitialBlocks P.Index) × ℚ) × ℤ)))
  modelsNat := SpectrumOrders.sum_modelsNat _
  Hilbert := H P
  additive := inferInstance
  inner := inferInstance
  complete := inferInstance
  separable := @Classification.Presentation.withLp_separable P.Hilbert (L2 ℕ)
    _ _ _ (Classification.Presentation.l2_separable ℕ)

private def baseData : Data P.Index (Envelope P.Index) P.Hilbert (H P) :=
  ⟨canonical P.modelsNat,⟨1,Or.inl rfl⟩,
    { toLinearMap :=
        (WithLp.linearEquiv 2 ℝ (P.Hilbert × L2 ℕ)).symm.toLinearMap.comp
          (LinearMap.inl ℝ P.Hilbert (L2 ℕ))
      norm_map' := fun k => by
        change ‖WithLp.toLp 2 (k,(0 : L2 ℕ))‖ = ‖k‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp }⟩

variable [Countable (LowerSet (IndexBlocks.NoninitialBlocks P.Index))]

local instance envelope_countable : Countable (Envelope P.Index) := (envelopePresentation P).countable

/-- The positive coordinate embedding into the common envelope. -/
def baseElementary : ElementaryEmbedding (banachModel.{0,0} P.Space) (banachModel.{0,0} (Z P)) := by
  letI : TopologicalSpace.SeparableSpace (H P) := (envelopePresentation P).separable
  exact converse (baseData P)

theorem baseElementary_val (r : ℚ≥0) (x : RationalNormBall P.Space r) :
    (baseElementary P r x).val.val = WithLp.toLp 2
      (coordinateMap (canonical P.modelsNat) x.val.val.fst, WithLp.toLp 2 (x.val.val.snd,0)) := by
  letI : TopologicalSpace.SeparableSpace (H P) := (envelopePresentation P).separable
  have h := converse_val (baseData P) r x
  change (baseElementary P r x).val = (baseData P).linearMap x.val at h
  rw [h]
  have h' := (baseData P).linearMap_val x.val.val.fst x.val.val.snd
  change ((baseData P).linearMap x.val).val = _ at h'
  rw [h']
  change WithLp.toLp 2 ((1 : ℝ) • _,_) = _
  rw [one_smul]
  rfl

set_option maxHeartbeats 1600000 in
/-- All classified separable extensions embed into one countable envelope
over the chosen base map. -/
theorem exists_elementary_factor (Q : Classification.Presentation)
    (f : ElementaryEmbedding (banachModel.{0,0} P.Space) (banachModel.{0,0} Q.Space)) :
    ∃ g : ElementaryEmbedding (banachModel.{0,0} Q.Space) (banachModel.{0,0} (Z P)), g.comp f = baseElementary P := by
  letI := succOrderOfModelsNat P.modelsNat
  letI := succOrderOfModelsNat Q.modelsNat
  letI : TopologicalSpace.SeparableSpace (H P) := (envelopePresentation P).separable
  let d := forward P.modelsNat Q.modelsNat f
  obtain ⟨j,hj⟩ := exists_factor P.modelsNat Q.modelsNat d.order
  let a : Data Q.Index (Envelope P.Index) Q.Hilbert (H P) :=
    ⟨j,d.sign,hilbertExtension d.hilbert⟩
  let g := converse a
  refine ⟨g, ContinuousLogic.ElementaryEmbedding.ext fun r x => ?_⟩
  apply Subtype.ext
  apply (hilbertEquiv (Envelope P.Index) (H P)).injective
  have hf : (f r x).val = d.linearMap x.val := forward_val P.modelsNat Q.modelsNat f r x
  have hg : (g r (f r x)).val = a.linearMap (f r x).val := converse_val a r (f r x)
  have hv := d.linearMap_val x.val.val.fst x.val.val.snd
  change (d.linearMap x.val).val = _ at hv
  have hw := a.linearMap_val (f r x).val.val.fst (f r x).val.val.snd
  change (a.linearMap (f r x).val).val = _ at hw
  change (g r (f r x)).val.val = (baseElementary P r x).val.val
  rw [hg, hw, hf, hv, baseElementary_val]
  change WithLp.toLp 2 (d.sign.val • coordinateMap j
    (d.sign.val • coordinateMap d.order x.val.val.fst),
    hilbertExtension d.hilbert (d.hilbert x.val.val.snd)) =
      WithLp.toLp 2 (coordinateMap (canonical P.modelsNat) x.val.val.fst,
        WithLp.toLp 2 (x.val.val.snd,0))
  have hsign : d.sign.val * d.sign.val = 1 := by
    rcases d.sign.property with h | h <;> norm_num [h]
  rw [map_smul, smul_smul, hsign, one_smul, coordinate_comp _ _ _ hj, hilbertExtension_comp]

/-- Countably many block cuts imply separability in the uniform metric. -/
theorem separable_types : TopologicalSpace.SeparableSpace (Types P.Space) := by
  letI : TopologicalSpace.SeparableSpace (H P) := (envelopePresentation P).separable
  letI := Classification.Presentation.l2_separable (Envelope P.Index)
  letI := Classification.Presentation.l2_separable (Columns (Envelope P.Index))
  letI := Classification.Presentation.withLp_separable (L2 (Envelope P.Index)) (L2 (Columns (Envelope P.Index)))
  letI := Classification.Presentation.withLp_separable (Space (Envelope P.Index)) (H P)
  letI : TopologicalSpace.SeparableSpace (Z P) := by
    let g := (hilbertEquiv (Envelope P.Index) (H P)).symm
    exact g.surjective.denseRange.separableSpace g.continuous
  letI := P.space_separable
  let f := StepOne.linearIsometryOfBallEmbedding (baseElementary P).toEmbedding
  let s : Set (BoundedContinuousFunction (Ball P.Space) ℝ) := Set.range (profile f)
  have hs : TopologicalSpace.IsSeparable s := by
    change TopologicalSpace.IsSeparable (Set.range (profile f))
    exact TopologicalSpace.isSeparable_range (profile_lipschitz f).continuous
  have hsub : {p : BoundedContinuousFunction (Ball P.Space) ℝ |
      (p : Ball P.Space → ℝ) ∈ pointwiseTypes P.Space} ⊆ s := by
    intro p hp
    obtain ⟨Q,e,y,hy⟩ := realize_presentation P.models ⟨p,hp⟩
    obtain ⟨g,hg⟩ := exists_elementary_factor P Q e
    let G := StepOne.linearIsometryOfBallEmbedding g.toEmbedding
    refine ⟨g (1 : ℚ≥0) y, ?_⟩
    ext x
    rw [profile_apply, ← hy x, ← StepOne.linearIsometryOfBallEmbedding_on_ball g.toEmbedding]
    have hx : f x.val = G (e (1 : ℚ≥0) x).val := by
      change StepOne.linearIsometryOfBallEmbedding (baseElementary P).toEmbedding x.val = _
      rw [StepOne.linearIsometryOfBallEmbedding_on_ball (baseElementary P).toEmbedding (1 : ℚ≥0) x,
        StepOne.linearIsometryOfBallEmbedding_on_ball g.toEmbedding]
      exact congrArg (fun F : ElementaryEmbedding (banachModel.{0,0} P.Space) (banachModel.{0,0} (Z P)) =>
        (F (1 : ℚ≥0) x).val) hg.symm
    rw [hx, ← map_add, G.norm_map]
  exact (hs.mono hsub).separableSpace

end
end YTheoryNIP.NormTypeEnvelope
