import YTheoryNIP.ElementaryCellMap
import YTheoryNIP.PairSpan

/-! Elementary embeddings of the separable coordinate models (Theorem 3.13). -/

namespace YTheoryNIP.EmbeddingNormalForm

open NormFormula OmittedColumn HilbertCoordinates StepFour CellGraph
open ElementaryCoordinateEmbedding
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal RealInnerProductSpace FirstOrder

noncomputable section

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 80000

/-- The scalar on the coordinate part of an elementary embedding. -/
def Sign := {r : ℝ // r = 1 ∨ r = -1}

private def signIso (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ε : Sign) : H ≃ₗᵢ[ℝ] H :=
  if ε.val = 1 then LinearIsometryEquiv.refl ℝ H else LinearIsometryEquiv.neg ℝ

private theorem signIso_apply (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ε : Sign) (x : H) : signIso H ε x = ε.val • x := by
  rcases ε.property with h | h
  · simp [signIso, h]
  · simp [signIso, h, show (-1 : ℝ) ≠ 1 by norm_num]

variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J]
variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K']

structure Data (I J K K' : Type*) [LinearOrder I] [LinearOrder J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] where
  order : ElementaryOrderMap I J
  sign : Sign
  hilbert : K →ₗᵢ[ℝ] K'

def Data.linearMap (d : Data I J K K') : BanachSum I K →ₗ[ℝ] BanachSum J K' :=
  (hilbertEquiv J K').symm.toLinearMap.comp
    (((((signIso (Space J) d.sign).toLinearIsometry.comp (coordinateMap d.order)).withLpProdMap 2
      d.hilbert).toLinearMap).comp (hilbertEquiv I K).toLinearMap)

theorem Data.linearMap_val (d : Data I J K K') (z : Space I) (k : K) :
    (d.linearMap ⟨WithLp.toLp 2 (z,k)⟩).val =
      WithLp.toLp 2 (d.sign.val • coordinateMap d.order z,d.hilbert k) := by
  change WithLp.toLp 2 (signIso (Space J) d.sign (coordinateMap d.order z),d.hilbert k) = _
  rw [signIso_apply]

/-- Multiplying the coordinate component by a sign is a surjective Banach isometry. -/
def signAutomorphism (ε : Sign) : BanachSum J K' ≃ₗᵢ[ℝ] BanachSum J K' :=
  StepThree.renorm _ _ ((signIso (Space J) ε).withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ K'))
    (fun x => by
      change q J (signIso (Space J) ε x.fst) = q J x.fst
      rw [signIso_apply]
      rcases ε.property with h | h
      · simp [h]
      · simp [h])

omit [NoMaxOrder J] in
theorem signAutomorphism_val (ε : Sign) (z : Space J) (k : K') :
    (signAutomorphism (J := J) (K' := K') ε ⟨WithLp.toLp 2 (z,k)⟩).val =
      WithLp.toLp 2 (ε.val • z,k) := by
  change WithLp.toLp 2 (signIso (Space J) ε z,k) = _
  rw [signIso_apply]

variable [Countable I] [Countable J] [CompleteSpace K] [CompleteSpace K']
  [TopologicalSpace.SeparableSpace K] [TopologicalSpace.SeparableSpace K']

private abbrev Complement (V : K →ₗᵢ[ℝ] K') := V.toLinearMap.rangeᗮ

omit [CompleteSpace K'] [TopologicalSpace.SeparableSpace K] [TopologicalSpace.SeparableSpace K'] in
private theorem range_complete (V : K →ₗᵢ[ℝ] K') : CompleteSpace V.toLinearMap.range :=
  (completeSpace_congr (e := V.equivRange.toEquiv) V.equivRange.isometry.isUniformEmbedding).mp inferInstance

def hilbertSplit (V : K →ₗᵢ[ℝ] K') :
    WithLp 2 (K × Complement V) ≃ₗᵢ[ℝ] K' := by
  letI : CompleteSpace V.toLinearMap.range := range_complete V
  exact (V.equivRange.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (Complement V))).trans
    (V.toLinearMap.range.orthogonalDecomposition.symm)

omit [CompleteSpace K'] [TopologicalSpace.SeparableSpace K] [TopologicalSpace.SeparableSpace K'] in
theorem hilbertSplit_zero (V : K →ₗᵢ[ℝ] K') (k : K) :
    hilbertSplit V (WithLp.toLp 2 (k,0)) = V k := by
  letI : CompleteSpace V.toLinearMap.range := range_complete V
  change V.toLinearMap.range.orthogonalDecomposition.symm (WithLp.toLp 2 (V.equivRange k,0)) = _
  rw [Submodule.orthogonalDecomposition_symm_apply]
  exact add_zero _

private def hilbertChange (V : K →ₗᵢ[ℝ] K') :
    BanachSum J (WithLp 2 (K × Complement V)) ≃ₗᵢ[ℝ] BanachSum J K' :=
  StepThree.renorm _ _ ((LinearIsometryEquiv.refl ℝ (Space J)).withLpProdCongr 2 (hilbertSplit V))
    (fun _ => rfl)

/-- With the index coordinates fixed, any linear Hilbert isometry induces an elementary map. -/
def hilbertElementary (V : K →ₗᵢ[ℝ] K') :
    ContinuousLogic.ElementaryEmbedding (banachModel.{_,0} (BanachSum J K)) (banachModel.{_,0} (BanachSum J K')) := by
  have hcomplete : CompleteSpace (Complement V) := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hsep : TopologicalSpace.SeparableSpace (Complement V) :=
    Topology.IsEmbedding.subtypeVal.separableSpace
  exact (BanachBallPower.ballElementaryOfEquiv (hilbertChange (J := J) V)).comp
    ⟨BanachBallPower.ballEmbedding (AddHilbertSummand.canonical (I := J) (K := K) (X := Complement V)),
      @AddHilbertSummand.addHilbertSummand J _ _ _ K (Complement V) _ _ _ _ hcomplete hsep _⟩

omit [TopologicalSpace.SeparableSpace K] in
theorem hilbertElementary_val (V : K →ₗᵢ[ℝ] K') (r : ℚ≥0)
    (x : RationalNormBall (BanachSum J K) r) :
    (hilbertElementary (J := J) V r x).val.val = WithLp.toLp 2 (x.val.val.fst,V x.val.val.snd) := by
  change WithLp.toLp 2 (x.val.val.fst, hilbertSplit V (WithLp.toLp 2 (x.val.val.snd,0))) = _
  rw [hilbertSplit_zero]

/-- The converse of Theorem 3.13, on the prescribed closed rational-ball maps. -/
def converse (d : Data I J K K') :
    ContinuousLogic.ElementaryEmbedding (banachModel.{_,0} (BanachSum I K)) (banachModel.{_,0} (BanachSum J K')) :=
  (BanachBallPower.ballElementaryOfEquiv (signAutomorphism d.sign)).comp
    ((hilbertElementary d.hilbert).comp (ElementaryCoordinateEmbedding.elementary K d.order))

omit [TopologicalSpace.SeparableSpace K] in
theorem converse_val (d : Data I J K K') (r : ℚ≥0)
    (x : RationalNormBall (BanachSum I K) r) : (converse d r x).val = d.linearMap x.val := by
  apply (AugmentedSpace.linearEquiv (sumQ J K')).injective
  let a := ElementaryCoordinateEmbedding.elementary K d.order r x
  let b := hilbertElementary d.hilbert r a
  change (signAutomorphism d.sign b.val).val = (d.linearMap x.val).val
  have h : b.val.val = WithLp.toLp 2 (coordinateMap d.order x.val.val.fst,d.hilbert x.val.val.snd) := by
    rw [hilbertElementary_val]
    rfl
  change WithLp.toLp 2 (signIso (Space J) d.sign b.val.val.fst,b.val.val.snd) = _
  rw [h]
  rfl

section Forward

variable [SuccOrder I] [SuccOrder J]
    (hI : OrderPresentation.ModelsNat I) (hJ : OrderPresentation.ModelsNat J)
    (Φ : ContinuousLogic.ElementaryEmbedding
      (banachModel.{_,0} (BanachSum I K)) (banachModel.{_,0} (BanachSum J K')))

private abbrev sourceTheory : Theory.Models theoryY (banachModel.{_,0} (BanachSum I K)) :=
  Lemma37.stepThree hI

private abbrev targetTheory : Theory.Models theoryY (banachModel.{_,0} (BanachSum J K')) :=
  Lemma37.stepThree hJ

private abbrev banachMap : BanachSum I K →ₗᵢ[ℝ] BanachSum J K' :=
  StepOne.linearIsometryOfBallEmbedding Φ.toEmbedding

include hI hJ in
omit [SuccOrder I] [SuccOrder J] in
private theorem recover_quantities (x : BanachSum I K) :
    recover .hilbert (banachMap Φ x) = recover .hilbert x ∧
    recover .seminorm (banachMap Φ x) = recover .seminorm x := by
  obtain ⟨r,hr,hx⟩ := existsBall x
  let a : RationalNormBall (BanachSum I K) r := ⟨x,hx⟩
  have h (k : Quantity) : k.value (banachModel.{_,0} (BanachSum J K')) r (Φ r a) =
      k.value (banachModel.{_,0} (BanachSum I K)) r a := by
    cases k
    · change hilbertNormValue (banachModel.{_,0} (BanachSum J K')) r (Φ r a) =
        hilbertNormValue (banachModel.{_,0} (BanachSum I K)) r a
      exact (StepOne.quantities_along_elementary Φ r a).1
    · change qValue (banachModel.{_,0} (BanachSum J K')) r (Φ r a) =
        qValue (banachModel.{_,0} (BanachSum I K)) r a
      exact (StepOne.quantities_along_elementary Φ r a).2
  have hm := StepOne.linearIsometryOfBallEmbedding_on_ball Φ.toEmbedding r a
  have he (k : Quantity) : recover k (banachMap Φ x) = recover k x := calc
    _ = recover k (Φ r a).val := congrArg (recover k) hm
    _ = k.value (banachModel.{_,0} (BanachSum J K')) r (Φ r a) := recover_eq_ball k (targetTheory hJ) hr _
    _ = k.value (banachModel.{_,0} (BanachSum I K)) r a := h k
    _ = _ := (recover_eq_ball k (sourceTheory hI) hr a).symm
  exact ⟨he _, he _⟩

/-- The map of the underlying concrete Hilbert carriers preserves the inner product. -/
def recoveredHilbertMap : HilbertSum I K →ₗᵢ[ℝ] HilbertSum J K' where
  toLinearMap := (hilbertEquiv J K').toLinearMap.comp ((banachMap Φ).toLinearMap.comp
    (hilbertEquiv I K).symm.toLinearMap)
  norm_map' x := by
    have h := (recover_quantities hI hJ Φ (⟨x⟩ : BanachSum I K)).1
    rw [recover_h_sum J K' (targetTheory hJ), recover_h_sum I K (sourceTheory hI)] at h
    exact h

private abbrev cellIsoI := sumGraphIso I K (sourceTheory hI)
private abbrev cellIsoJ := sumGraphIso J K' (targetTheory hJ)

/-- The elementary map on cells induced by the intrinsic signed-pair quotient. -/
def graphMap : Cell I ↪ₑ[CellGraph.language] Cell J :=
  (cellIsoJ hJ).symm.toElementaryEmbedding.comp
    ((quotientElementaryEmbedding (M := sumModel I K (sourceTheory hI))
      (N := sumModel J K' (targetTheory hJ)) Φ).comp (cellIsoI hI).toElementaryEmbedding)

/-- The order part of the normal form, recovered from the elementary first-row map. -/
def orderMap : ElementaryOrderMap I J :=
  ElementaryCellMap.recoverOrder (graphMap hI hJ Φ) hI hJ

theorem graphMap_cell (e : Cell I) :
    graphMap hI hJ Φ e = ElementaryCellMap.cells (orderMap hI hJ Φ) e :=
  ElementaryCellMap.cell_eq _ hI hJ e

private theorem signs_exist (e : Cell I) :
    ∃ ε : Sign, recoveredHilbertMap hI hJ Φ (pair I K e) =
      ε.val • pair J K' (graphMap hI hJ Φ e) := by
  let a := pairEdge I K (sourceTheory hI) e
  let b := pairEdge J K' (targetTheory hJ) (graphMap hI hJ Φ e)
  let y := mapEdge (M := sumModel I K (sourceTheory hI))
    (N := sumModel J K' (targetTheory hJ)) Φ a
  have h : classOfEdge _ y = classOfEdge _ b := by
    exact ((cellIsoJ hJ).apply_symm_apply
      (quotientElementaryEmbedding (M := sumModel I K (sourceTheory hI))
        (N := sumModel J K' (targetTheory hJ)) Φ (cellIsoI hI e))).symm
  have he : y = b ∨ y = negEdge _ b := Quotient.exact h
  have hm := StepOne.linearIsometryOfBallEmbedding_on_ball Φ.toEmbedding 2 a.val
  have hl : recoveredHilbertMap hI hJ Φ (pair I K e) =
      (y.val : RationalNormBall (BanachSum J K') 2).val.val :=
    congrArg (fun z : BanachSum J K' => z.val) hm
  rcases he with hpos | hneg
  · refine ⟨⟨1, Or.inl rfl⟩, ?_⟩
    rw [hl, hpos]
    exact (one_smul ℝ _).symm
  · refine ⟨⟨-1, Or.inr rfl⟩, ?_⟩
    rw [hl, hneg]
    exact (neg_one_smul ℝ _).symm

private def pairSign (e : Cell I) : Sign := Classical.choose (signs_exist hI hJ Φ e)

private theorem pairSign_spec (e : Cell I) :
    recoveredHilbertMap hI hJ Φ (pair I K e) =
      (pairSign hI hJ Φ e).val • pair J K' (graphMap hI hJ Φ e) :=
  Classical.choose_spec (signs_exist hI hJ Φ e)

private theorem pairSign_eq_of_incident (e e' : Cell I)
    (he : e.row = e'.row ∨ e.col = e'.col) : pairSign hI hJ Φ e = pairSign hI hJ Φ e' := by
  classical
  let ε := pairSign hI hJ Φ e
  let δ := pairSign hI hJ Φ e'
  let f := orderMap hI hJ Φ
  let c := ElementaryCellMap.cells f
  let r := ⟪pair I K e, pair I K e'⟫
  have hpos : 0 < r := by
    change 0 < ⟪pair I K e, pair I K e'⟫
    rw [pair_inner]
    rcases he with h | h
    · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_pos h]; split_ifs <;> norm_num
  have hinner : ⟪pair J K' (c e), pair J K' (c e')⟫ = r := by
    have hinj := (indexEmbedding f).injective
    change ⟪pair J K' (c e), pair J K' (c e')⟫ = ⟪pair I K e, pair I K e'⟫
    rw [pair_inner, pair_inner]
    change ((if f e.row = f e'.row then 1 else 0) + (if f e.col = f e'.col then 1 else 0)) / (2 : ℝ) = _
    have hrow : f e.row = f e'.row ↔ e.row = e'.row := hinj.eq_iff
    have hcol : f e.col = f e'.col ↔ e.col = e'.col := hinj.eq_iff
    rw [if_congr hrow rfl rfl, if_congr hcol rfl rfl]
  have h := (recoveredHilbertMap hI hJ Φ).inner_map_map (pair I K e) (pair I K e')
  rw [pairSign_spec, pairSign_spec, graphMap_cell, graphMap_cell, real_inner_smul_left,
    real_inner_smul_right] at h
  change ε.val * (δ.val * ⟪pair J K' (c e), pair J K' (c e')⟫) = r at h
  rw [hinner, ← mul_assoc] at h
  have hmul : ε.val * δ.val = 1 := (mul_right_cancel₀ hpos.ne' (h.trans (one_mul _).symm))
  apply Subtype.ext
  change ε.val = δ.val
  rcases ε.property with hε | hε <;> rcases δ.property with hδ | hδ <;>
    rw [hε,hδ] at hmul ⊢ <;> norm_num at hmul

private theorem pairSign_eq_corner (e : Cell I) : pairSign hI hJ Φ e = pairSign hI hJ Φ corner := by
  let p := firstRowCell (bot_lt_of_lt e.row_lt_col)
  exact (pairSign_eq_of_incident hI hJ Φ e p (Or.inr rfl)).trans
    (pairSign_eq_of_incident hI hJ Φ p corner (Or.inl rfl))

/-- The common sign, recovered from the corner. -/
def coordinateSign : Sign := pairSign hI hJ Φ corner

/-- The prescribed action holds on every normalized positive pair. -/
theorem globalSign_pair (e : Cell I) :
    recoveredHilbertMap hI hJ Φ (pair I K e) =
      (coordinateSign hI hJ Φ).val • pair J K' (ElementaryCellMap.cells (orderMap hI hJ Φ) e) := by
  rw [pairSign_spec, pairSign_eq_corner, graphMap_cell]
  rfl

private def leftInclusion (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : A →L[ℝ] WithLp 2 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ A B)

private def rightInclusion (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : B →L[ℝ] WithLp 2 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ A B)

omit [NoMaxOrder I] [NoMaxOrder J] [Countable I] [Countable J] [SuccOrder I] [SuccOrder J] in
private theorem coordinateMap_pair (f : ElementaryOrderMap I J) (e : Cell I) :
    coordinateMap f (pairVector e) = pairVector (ElementaryCellMap.cells f e) := by
  rw [pairVector, pairVector, map_smul, map_add, coordinateMap_row, coordinateMap_col]
  rfl

theorem recoveredHilbertMap_visible (z : Space I) :
    recoveredHilbertMap hI hJ Φ (WithLp.toLp 2 (z,0)) =
      WithLp.toLp 2 ((coordinateSign hI hJ Φ).val • coordinateMap (orderMap hI hJ Φ) z,0) := by
  let left := leftInclusion (Space I) K
  let right := leftInclusion (Space J) K'
  let f := orderMap hI hJ Φ
  let ε := coordinateSign hI hJ Φ
  let g := recoveredHilbertMap hI hJ Φ
  let A := g.toLinearMap.comp left.toLinearMap
  let B := right.toLinearMap.comp
    (((signIso (Space J) ε).toLinearIsometry.comp (coordinateMap f)).toLinearMap)
  have hd : DenseRange (Submodule.span ℝ (Set.range (pairVector (I := I)))).subtype :=
    pairVector_dense.denseRange_val
  have hA : Continuous A := g.continuous.comp left.continuous
  have hB : Continuous B := right.continuous.comp ((signIso (Space J) ε).continuous.comp
    (coordinateMap f).continuous)
  have hect (z : Space I) : A z = B z := by
    apply isClosed_property hd (isClosed_eq hA hB) ?_ z
    intro z
    have hspan : Submodule.span ℝ (Set.range (pairVector (I := I))) ≤ (A-B).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      change A (pairVector e) - B (pairVector e) = 0
      rw [sub_eq_zero]
      have ha : left (pairVector e) = pair I K e := by
        change WithLp.toLp 2 (pairVector e,0) = _
        simp only [pairVector, pair, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
      change g (left (pairVector e)) = right (signIso (Space J) ε (coordinateMap f (pairVector e)))
      rw [ha, globalSign_pair, coordinateMap_pair, signIso_apply]
      change (coordinateSign hI hJ Φ).val • pair J K' (ElementaryCellMap.cells f e) =
        WithLp.toLp 2 (ε.val • pairVector (ElementaryCellMap.cells f e),0)
      simp only [pairVector, pair, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
      rfl
    exact sub_eq_zero.mp (hspan z.property)
  have hz := hect z
  change recoveredHilbertMap hI hJ Φ (WithLp.toLp 2 (z,0)) =
    WithLp.toLp 2 (signIso (Space J) ε (coordinateMap f z),0) at hz
  rwa [signIso_apply] at hz

private theorem recoveredHilbertMap_kernel (k : K) :
    (recoveredHilbertMap hI hJ Φ (WithLp.toLp 2 (0,k))).fst = 0 := by
  let x : BanachSum I K := ⟨WithLp.toLp 2 (0,k)⟩
  have hs : recover .seminorm x = 0 := (recover_q_zero_iff I K (sourceTheory hI) x).mpr rfl
  have ht := (recover_quantities hI hJ Φ x).2.trans hs
  exact (recover_q_zero_iff J K' (targetTheory hJ) _).mp ht

/-- The Hilbert isometric embedding is the restriction of the recovered map to the kernel. -/
def kernelMap : K →ₗᵢ[ℝ] K' where
  toLinearMap := (WithLp.sndL 2 ℝ (Space J) K').toLinearMap.comp
    ((recoveredHilbertMap hI hJ Φ).toLinearMap.comp (rightInclusion (Space I) K).toLinearMap)
  norm_map' k := by
    let x := WithLp.toLp 2 ((0 : Space I),k)
    let y := recoveredHilbertMap hI hJ Φ x
    have hnorm : ‖y‖ = ‖x‖ := (recoveredHilbertMap hI hJ Φ).norm_map x
    change ‖y.snd‖ = ‖k‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have e : ‖y‖ ^ 2 = ‖x‖ ^ 2 := congrArg (fun a : ℝ => a^2) hnorm
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      show y.fst = 0 from recoveredHilbertMap_kernel hI hJ Φ k] at e
    simpa [x] using e

private theorem hilbertMap_kernel_val (k : K) :
    recoveredHilbertMap hI hJ Φ (WithLp.toLp 2 (0,k)) =
      WithLp.toLp 2 (0,kernelMap hI hJ Φ k) := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (recoveredHilbertMap_kernel hI hJ Φ k) rfl

/-- The order, sign and kernel map recovered from a given elementary embedding. -/
def forward : Data I J K K' :=
  ⟨orderMap hI hJ Φ, coordinateSign hI hJ Φ, kernelMap hI hJ Φ⟩

theorem forward_linearMap (x : BanachSum I K) :
    banachMap Φ x = (forward hI hJ Φ).linearMap x := by
  apply (hilbertEquiv J K').injective
  let g := recoveredHilbertMap hI hJ Φ
  change g x.val = ((forward hI hJ Φ).linearMap x).val
  have hx : x.val = WithLp.toLp 2 (x.val.fst,0) + WithLp.toLp 2 (0,x.val.snd) := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [hx, map_add]
  rw [recoveredHilbertMap_visible, hilbertMap_kernel_val]
  have h := (forward hI hJ Φ).linearMap_val x.val.fst x.val.snd
  change _ = ((forward hI hJ Φ).linearMap ⟨WithLp.toLp 2 (x.val.fst,x.val.snd)⟩).val
  rw [h]
  apply WithLp.ofLp_injective 2
  exact Prod.ext (add_zero _) (zero_add _)

/-- The recovered normal form agrees on every closed rational ball. -/
theorem forward_val (r : ℚ≥0) (x : RationalNormBall (BanachSum I K) r) :
    (Φ r x).val = (forward hI hJ Φ).linearMap x.val :=
  (StepOne.linearIsometryOfBallEmbedding_on_ball Φ.toEmbedding r x).symm.trans
    (forward_linearMap hI hJ Φ x.val)

end Forward
omit [Countable I] [Countable J] [CompleteSpace K] [CompleteSpace K']
  [TopologicalSpace.SeparableSpace K] [TopologicalSpace.SeparableSpace K'] in
/-- A displayed normal form is determined by its underlying real-linear map. -/
theorem data_unique {d e : Data I J K K'} (h : d.linearMap = e.linearMap) : d = e := by
  classical
  have hrow (i : I) :
      d.sign.val • row (J := Columns J) (d.order i) =
        e.sign.val • row (J := Columns J) (e.order i) := by
    let z : Space I := row i
    let x : BanachSum I K := ⟨WithLp.toLp 2 (z,0)⟩
    have hx := LinearMap.congr_fun h x
    have hv := congrArg (fun y : BanachSum J K' => y.val) hx
    change (d.linearMap ⟨WithLp.toLp 2 (z,0)⟩).val =
      (e.linearMap ⟨WithLp.toLp 2 (z,0)⟩).val at hv
    rw [Data.linearMap_val, Data.linearMap_val] at hv
    have hs := congrArg WithLp.fst hv
    change d.sign.val • coordinateMap d.order (row i) = e.sign.val • coordinateMap e.order (row i) at hs
    rwa [coordinateMap_row, coordinateMap_row] at hs
  have hcoef (a b : J) : ⟪row (J := Columns J) a, row b⟫ = if a = b then 1 else 0 := by
    rw [inner_row]
    exact unit_apply a b
  have htest (i : I) :
      d.sign.val = e.sign.val * (if e.order i = d.order i then 1 else 0) := by
    have hi := congrArg (fun z : Space J => ⟪z, row (d.order i)⟫) (hrow i)
    simpa only [real_inner_smul_left, hcoef, if_pos rfl, if_true, mul_one] using hi
  have hnonzero : d.sign.val ≠ 0 := by
    rcases d.sign.property with h | h <;> rw [h] <;> norm_num
  have hi (i : I) : e.order i = d.order i := by
    by_contra hne
    exact hnonzero (by simpa only [if_neg hne, mul_zero] using htest i)
  have ho : d.order = e.order := by
    letI := OrderPresentation.structureOfOrder I
    letI := OrderPresentation.structureOfOrder J
    exact FirstOrder.Language.ElementaryEmbedding.ext fun i => (hi i).symm
  have hs : d.sign = e.sign := Subtype.ext (by simpa only [hi, if_pos rfl, if_true, mul_one] using htest ⊥)
  have hk : d.hilbert = e.hilbert := by
    ext k
    have hv := LinearMap.congr_fun h (⟨WithLp.toLp 2 (0,k)⟩ : BanachSum I K)
    have hw := congrArg (fun y : BanachSum J K' => y.val) hv
    change (d.linearMap ⟨WithLp.toLp 2 (0,k)⟩).val = (e.linearMap ⟨WithLp.toLp 2 (0,k)⟩).val at hw
    rw [Data.linearMap_val, Data.linearMap_val] at hw
    exact congrArg WithLp.snd hw
  cases d
  cases e
  simp_all only

variable [SuccOrder I] [SuccOrder J]

/-- Theorem 3.13, forward direction and uniqueness in the rational Banach-ball language. -/
theorem theorem3_13 (hI : OrderPresentation.ModelsNat I) (hJ : OrderPresentation.ModelsNat J)
    (Φ : ContinuousLogic.ElementaryEmbedding
      (banachModel.{_,0} (BanachSum I K)) (banachModel.{_,0} (BanachSum J K'))) :
    ∃! d : Data I J K K', ∀ (r : ℚ≥0) (x : RationalNormBall (BanachSum I K) r),
      (Φ r x).val = d.linearMap x.val := by
  refine ⟨forward hI hJ Φ, forward_val hI hJ Φ, fun d hd => ?_⟩
  apply data_unique
  ext x
  obtain ⟨r,_,hx⟩ := existsBall x
  exact (hd r ⟨x,hx⟩).symm.trans (forward_val hI hJ Φ r ⟨x,hx⟩)

/-- The normal-form triples are in bijection with the elementary ball embeddings. -/
theorem converse_bijective (hI : OrderPresentation.ModelsNat I) (hJ : OrderPresentation.ModelsNat J) :
    Function.Bijective (converse (I := I) (J := J) (K := K) (K' := K')) := by
  constructor
  · intro a b h
    obtain ⟨d,_,hd⟩ := theorem3_13 hI hJ (converse a)
    exact (hd a (converse_val a)).trans (hd b (h ▸ converse_val b)).symm
  · intro Φ
    refine ⟨forward hI hJ Φ, ContinuousLogic.ElementaryEmbedding.ext fun r x => ?_⟩
    exact Subtype.ext ((converse_val _ r x).trans (forward_val hI hJ Φ r x).symm)

end
end YTheoryNIP.EmbeddingNormalForm
