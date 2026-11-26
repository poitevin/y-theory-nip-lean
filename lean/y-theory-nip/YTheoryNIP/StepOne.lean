import YTheoryNIP.StepOnePowerGraph
import YTheoryNIP.StepOneHilbertComparison
import YTheoryNIP.StepOneLinearEmbedding

/-! Step 1 of Theorem 3.9, starting with the given elementary embedding. -/

namespace YTheoryNIP.StepOne

open FirstOrder Filter ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open NormFormula NormFormula.HalfGraph
open scoped FirstOrder NNReal

noncomputable section

variable {Ω M : Type} (U : Ultrafilter Ω) [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The analytic power with its intrinsic second-ball edge construction. -/
def analyticModel : SecondBallModel.{0} :=
  SecondBallModel.ofBanach (BanachUltrapower U Y)
    (((ContinuousLogic.ElementaryEmbedding.ofIsomorphism (ballPowerIso U)).models_iff theoryY).mp
      (ultrapowerModel U).modelsY)

/-- The actual intrinsic quotient of the analytic Banach ultrapower is the
reflexive cell graph of the index order ultrapower. -/
def analyticGraphIso : IntrinsicSignClass (analyticModel U) ≃[CellGraph.language]
    CellGraph.Cell (Index U) := by
  let toLogic : ContinuousLogic.ElementaryEmbedding (analyticModel U).pre (ultrapowerModel U).pre :=
    ContinuousLogic.ElementaryEmbedding.ofIsomorphism (ballPowerIso U).symm
  let toAnalytic : ContinuousLogic.ElementaryEmbedding (ultrapowerModel U).pre (analyticModel U).pre :=
    ContinuousLogic.ElementaryEmbedding.ofIsomorphism (ballPowerIso U)
  let g := powerCellEmbedding U toLogic
  have hsurj : Function.Surjective g := by
    intro c
    let x := powerPair U c
    refine ⟨classOfEdge _ (mapEdge toAnalytic x), ?_⟩
    have h : mapEdge toLogic (mapEdge toAnalytic x) = x := by
      apply Subtype.ext
      let e := (ballPowerIso U).toEquiv (2 : ℚ≥0)
      change e.symm (e x.val) = x.val
      exact e.symm_apply_apply x.val
    change (powerGraphIso U).symm (classOfEdge _ (mapEdge toLogic (mapEdge toAnalytic x))) = c
    rw [h]
    exact (powerGraphIso U).symm_apply_apply c
  exact { toEquiv := Equiv.ofBijective g ⟨g.injective, hsurj⟩
          map_fun' := fun f => nomatch f
          map_rel' := fun r a => g.map_rel r a }

variable (f : ContinuousLogic.ElementaryEmbedding (banachModel M) (analyticPowerPre U))

/-- The given embedding, with its codomain expressed as the completed logical power. -/
def logicalEmbedding :
    ContinuousLogic.ElementaryEmbedding (banachModel M) (ultrapowerModel U).pre :=
  (ContinuousLogic.ElementaryEmbedding.ofIsomorphism (ballPowerIso U).symm).comp f

/-- The Hilbert-space image of the source, using the linear map determined by
the given embedding of rational balls. -/
def hilbertEmbedding : M →L[ℝ] BanachUltrapower U HilbertSpace :=
  (ultraToHilbert U).comp (linearIsometryOfBallEmbedding f.toEmbedding).toContinuousLinearMap

abbrev sourceImage := (hilbertEmbedding U f).toLinearMap.range

private theorem sourceImage_closed [CompleteSpace M] : IsClosed (sourceImage U f : Set (BanachUltrapower U HilbertSpace)) := by
  have ha : AntilipschitzWith ⟨Real.sqrt 3, Real.sqrt_nonneg _⟩ (hilbertEmbedding U f) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h := (norm_ultraToHilbert_comparisons U (linearIsometryOfBallEmbedding f.toEmbedding (x - y))).2
    rw [LinearIsometry.norm_map] at h
    exact h
  exact (ha.isUniformInducing (hilbertEmbedding U f).uniformContinuous).isComplete_range.isClosed

variable [CompleteSpace M] (hM : Theory.Models theoryY (banachModel M))

abbrev sourceModel := SecondBallModel.ofBanach M hM

/-- The elementary embedding on the whole intrinsic quotient, expressed in
the canonical index cells. -/
def embeddedCells : IntrinsicSignClass (sourceModel hM) ↪ₑ[CellGraph.language] CellGraph.Cell (Index U) :=
  powerCellEmbedding U (logicalEmbedding U f)

abbrev indexSet : Set (Index U) := recoveredIndices (embeddedCells U f hM)

/-- On J, successor corresponds to the first row of the source graph. -/
def embeddedFirstRowOrderIso :
    {i : Index U // i ∈ indexSet U f hM} ≃[CellGraph.language]
      OrderRelativization.Row (IntrinsicSignClass (sourceModel hM)) :=
  recoveredRowIso (embeddedCells U f hM)

private theorem hilbertEmbedding_edge (x : Edge (sourceModel hM)) :
    hilbertEmbedding U f (x.val : RationalNormBall M 2).val =
      ballToHilbert U 2 (mapEdge (logicalEmbedding U f) x).val := by
  rw [ballToHilbert_eq]
  change ultraToHilbert U (linearIsometryOfBallEmbedding f.toEmbedding
    (x.val : RationalNormBall M 2).val) = _
  rw [linearIsometryOfBallEmbedding_on_ball]
  congr 1
  let y := f.toEmbedding.toFun (2 : ℚ≥0) x.val
  let e := (ballPowerIso U).toEquiv (2 : ℚ≥0)
  change y.val = (e (e.symm y)).val
  rw [Equiv.apply_symm_apply]

/-- The image of the source's actual intrinsic zero set, with both signs. -/
theorem signedEdge_image :
    Set.range (fun x : Edge (sourceModel hM) =>
      hilbertEmbedding U f (x.val : RationalNormBall M 2).val) =
      signedPairsOver (ultraRow U) (ultraColumn U) (indexSet U f hM) := by
  simp only [hilbertEmbedding_edge]
  exact power_signed_image_eq U (M := sourceModel hM) (logicalEmbedding U f)

private theorem pair_mem_sourceImage (e : CellGraph.Cell (Index U))
    (he : e ∈ Set.range (embeddedCells U f hM)) :
    ultraPair U e ∈ sourceImage U f := by
  have hi := (cell_mem_image_iff _ e).mp he
  have hp : ultraPair U e ∈ signedPairsOver (ultraRow U) (ultraColumn U) (indexSet U f hM) :=
    ⟨e, hi.1, hi.2, Or.inl rfl⟩
  rw [← signedEdge_image U f hM] at hp
  obtain ⟨x, hx⟩ := hp
  exact ⟨(x.val : RationalNormBall M 2).val, hx⟩

set_option maxHeartbeats 800000 in
/-- Step 1 in the analytic Banach ultrapower, with the pure rational-ball
elementary embedding supplied explicitly. The ambient graph is identified
by `analyticGraphIso` through the derived isomorphism `ballPowerIso`. -/
theorem stepOne [TopologicalSpace.SeparableSpace M] :
    let J := indexSet U f hM
    ⊥ ∈ J ∧ Order.succ ⊥ ∈ J ∧
    (∀ i ∈ J, Order.succ i ∈ J ∧ Order.pred i ∈ J) ∧
    ({i : Index U // i ∈ J} ⊨ CellGraph.language.completeTheory ℕ) ∧ J.Countable ∧
    (∀ e : CellGraph.Cell (Index U), e ∈ Set.range (embeddedCells U f hM) ↔
      e.row ∈ J ∧ e.col ∈ J) ∧
    Set.range (fun x : Edge (sourceModel hM) =>
      hilbertEmbedding U f (x.val : RationalNormBall M 2).val) =
      signedPairsOver (ultraRow U) (ultraColumn U) J ∧
    (∀ i ∈ J, ultraRow U i ∈ sourceImage U f) ∧
    (∀ j ∈ J, (⊥ : Index U) < j → ultraColumn U j ∈ sourceImage U f) := by
  dsimp only
  refine ⟨bot_mem_recoveredIndices (embeddedCells U f hM),
    firstSuccessor_mem_recoveredIndices (embeddedCells U f hM), ?_, ?_, ?_,
    cell_mem_image_iff (embeddedCells U f hM), signedEdge_image U f hM, ?_, ?_⟩
  · intro i hi
    exact ⟨succ_mem_recoveredIndices (embeddedCells U f hM) hi,
      pred_mem_recoveredIndices (embeddedCells U f hM) hi⟩
  · exact power_recoveredIndices_models_nat U (M := sourceModel hM) (logicalEmbedding U f)
  all_goals
    have hS : IsClosed (sourceImage U f : Set (BanachUltrapower U HilbertSpace)) :=
      sourceImage_closed U f
    have hF : Orthonormal ℝ (ultraColumn U) :=
      (ultraCoordinates_orthonormal U).comp (fun j : Index U => (true,j))
        (fun _ _ h => congrArg Prod.snd h)
    have hp := pair_mem_sourceImage U f hM
  · let S := sourceImage U f
    let k (x : M) : S := ⟨hilbertEmbedding U f x, x, rfl⟩
    have hk : Function.Surjective k := by
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    haveI : TopologicalSpace.SeparableSpace S :=
      hk.denseRange.separableSpace ((hilbertEmbedding U f).continuous.subtype_mk _)
    exact recoveredIndices_countable (embeddedCells U f hM) S (ultraRow U) (ultraColumn U) hS hF hp
  · intro i hi
    exact rowVector_mem (embeddedCells U f hM) (sourceImage U f) (ultraRow U) (ultraColumn U)
      hS hF hp hi
  · intro j hj hpos
    exact columnVector_mem (embeddedCells U f hM) (sourceImage U f) (ultraRow U) (ultraColumn U)
      hS hF hp hj hpos

end
end YTheoryNIP.StepOne
