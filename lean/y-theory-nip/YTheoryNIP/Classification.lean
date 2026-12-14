import YTheoryNIP.ElementaryUltrapower
import YTheoryNIP.StepTwo
import YTheoryNIP.StepFour
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Topology.Algebra.Module.Basic

/-! Theorem 3.9: classification of the separable rational Banach-ball models. -/

namespace YTheoryNIP.Classification

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula Filter
open NormFormula NormFormula.HalfGraph HilbertCoordinates
open scoped FirstOrder NNReal ENNReal

noncomputable section

/-- The parameters of a concrete model in Theorem 3.9. -/
structure Presentation where
  Index : Type
  order : LinearOrder Index
  countable : Countable Index
  modelsNat : @OrderPresentation.ModelsNat Index order.toLT
  Hilbert : Type
  additive : NormedAddCommGroup Hilbert
  inner : @InnerProductSpace ℝ Hilbert _ additive.toSeminormedAddCommGroup
  complete : @CompleteSpace Hilbert additive.toUniformSpace
  separable : @TopologicalSpace.SeparableSpace Hilbert additive.toUniformSpace.toTopologicalSpace

attribute [instance] Presentation.order Presentation.countable Presentation.additive
  Presentation.inner Presentation.complete Presentation.separable

namespace Presentation

variable (P : Presentation)

instance orderBot : OrderBot P.Index := OrderPresentation.orderBotOfModelsNat P.modelsNat
instance noMaxOrder : NoMaxOrder P.Index := OrderPresentation.noMaxOfModelsNat P.modelsNat

abbrev Space := OmittedColumn.BanachSum P.Index P.Hilbert
abbrev Base := StepThree.Base P.Index

theorem models : Theory.Models theoryY (banachModel P.Space) :=
  Lemma37.stepThree P.modelsNat

theorem l2_separable (I : Type*) [Countable I] :
    TopologicalSpace.SeparableSpace (L2 I) := by
  let b := l2Basis I
  have h := (Set.countable_range b).isSeparable.span (R := ℝ)
  have hc := h.closure
  change TopologicalSpace.IsSeparable
    (↑((Submodule.span ℝ (Set.range b)).topologicalClosure) : Set (L2 I)) at hc
  rw [b.dense_span, Submodule.top_coe] at hc
  exact TopologicalSpace.isSeparable_univ_iff.mp hc

theorem withLp_separable (H K : Type*) [NormedAddCommGroup H] [NormedAddCommGroup K]
    [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace K] :
    TopologicalSpace.SeparableSpace (WithLp 2 (H × K)) :=
  (WithLp.homeomorphProd 2 H K).symm.surjective.denseRange.separableSpace
    (WithLp.homeomorphProd 2 H K).symm.continuous

theorem space_separable : TopologicalSpace.SeparableSpace P.Space := by
  letI := l2_separable P.Index
  letI := l2_separable (OmittedColumn.Columns P.Index)
  letI := withLp_separable (L2 P.Index) (L2 (OmittedColumn.Columns P.Index))
  letI := withLp_separable (OmittedColumn.Space P.Index) P.Hilbert
  let g := (OmittedColumn.hilbertEquiv P.Index P.Hilbert).symm
  exact g.surjective.denseRange.separableSpace g.continuous

/-- The specified zero-summand inclusion is elementary. -/
def baseElementary : ElementaryEmbedding (banachModel P.Base) (banachModel P.Space) :=
  StepThree.baseElementary P.Index

theorem baseElementary_apply (r : ℚ≥0) (x : RationalNormBall P.Base r) :
    (baseElementary P r x).val.val = WithLp.toLp 2 (x.val.val, 0) := rfl

theorem isometry_iff (Q : Presentation) :
    Nonempty (P.Space ≃ₗᵢ[ℝ] Q.Space) ↔
      Nonempty (P.Index ≃o Q.Index) ∧
      HilbertDimension.dimension P.Hilbert = HilbertDimension.dimension Q.Hilbert :=
  StepFour.stepFour P.modelsNat Q.modelsNat

end Presentation

section Source

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]

omit [CompleteSpace M] in
/-- The elementary embedding into the analytic Banach ultrapower used by Step 1. -/
theorem exists_analyticEmbedding (hM : Theory.Models theoryY (banachModel M)) :
    ∃ (Ω : Type) (U : Ultrafilter Ω),
      Nonempty (ElementaryEmbedding (banachModel M) (StepOne.analyticPowerPre U)) := by
  let A := standardRationalBanachBallStructure (E := M)
  let B := standardRationalBanachBallStructure (E := Y)
  have h : ElementarilyEquivalent A.toPrestructure B.toPrestructure :=
    fun φ => (Theory.elementarilyEquivalent_of_models_completeTheory concreteY (banachModel M) hM φ).symm
  obtain ⟨U, ⟨f⟩⟩ := ElementaryUltrapower.exists_elementaryEmbedding A B h
  exact ⟨_, U, ⟨(ElementaryEmbedding.ofIsomorphism (BanachBallPower.ballPowerIso U Y)).comp f⟩⟩

private def splitNorm (I K : Type) [LinearOrder I] [OrderBot I]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] :
    OmittedColumn.BanachSum I K ≃ₗᵢ[ℝ] WithLp 2 (StepThree.Base I × K) where
  toLinearEquiv := (AugmentedSpace.linearEquiv (OmittedColumn.sumQ I K)).trans
    (((AugmentedSpace.linearEquiv (OmittedColumn.q I)).symm.prodCongr
      (LinearEquiv.refl ℝ K)).withLpCongr 2)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, OmittedColumn.norm_sq]
    change augmentedNorm (OmittedColumn.q I) x.val.fst ^ 2 + ‖x.val.snd‖ ^ 2 = _
    rw [augmentedNorm_sq, WithLp.prod_norm_sq_eq_of_L2 x.val]
    ring

section WithEmbedding

variable {Ω : Type} (U : Ultrafilter Ω)
  (f : ElementaryEmbedding (banachModel M) (StepOne.analyticPowerPre U))
  (hM : Theory.Models theoryY (banachModel M))

local notation "R" => StepTwo.Rows U f hM
local notation "C" => StepTwo.Columns U f hM
local notation "K" => StepTwo.complement U f hM

private def columnsEquiv [OrderBot R]
    (hb : (⊥ : R).val = (⊥ : StepOne.Index U)) : OmittedColumn.Columns R ≃ C where
  toFun j := ⟨j.val.val, j.val.property, by simpa only [← hb] using j.property⟩
  invFun j := ⟨⟨j.val, j.property.1⟩, by
    change (⊥ : R).val < j.val
    rw [hb]
    exact j.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairsEquiv : CellGraph.Cell R ≃ StepTwo.Pairs U f hM where
  toFun p := ⟨⟨p.row.val, p.col.val, p.row_lt_col⟩, p.row.property, p.col.property⟩
  invFun p := ⟨⟨p.val.row, p.property.1⟩, ⟨p.val.col, p.property.2⟩, p.val.row_lt_col⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def visibleIso [OrderBot R] (hb : (⊥ : R).val = (⊥ : StepOne.Index U)) :
    OmittedColumn.Space R ≃ₗᵢ[ℝ] StepTwo.CoordinateSpace U f hM :=
  (LinearIsometryEquiv.refl ℝ (L2 R)).withLpProdCongr 2 (reindexL2 (columnsEquiv U f hM hb))

private theorem visible_q [OrderBot R] (hb : (⊥ : R).val = (⊥ : StepOne.Index U))
    (x : OmittedColumn.Space R) :
    StepTwo.qJ U f hM (visibleIso U f hM hb x) = OmittedColumn.q R x := by
  rw [StepTwo.qJ_apply, OmittedColumn.q_apply]
  symm
  apply (pairsEquiv U f hM).iSup_congr
  intro p
  let c : OmittedColumn.Columns R := (OmittedColumn.pairIndices R p).2
  change |x.fst p.row + reindexL2 (columnsEquiv U f hM hb) x.snd
      (columnsEquiv U f hM hb c)| = |x.fst p.row + x.snd c|
  rw [reindexL2_apply]

variable [TopologicalSpace.SeparableSpace M]

private def recoveredPresentation : Presentation where
  Index := R
  order := inferInstance
  countable := (StepTwo.stepTwo U f hM).1
  modelsNat := by
    have ht := (StepTwo.stepTwo U f hM).2.1
    let G := CellGraph.language
    have hs : (inferInstance : G.Structure R) = OrderPresentation.structureOfOrder R := by
      apply FirstOrder.Language.Structure.ext
      · funext n symbol
        cases symbol
      · funext n symbol a
        cases symbol
        rfl
    unfold OrderPresentation.ModelsNat
    rwa [← hs]
  Hilbert := K
  additive := inferInstance
  inner := inferInstance
  complete := StepTwo.complement_complete U f hM
  separable := StepTwo.complement_separable U f hM

private def recoveredIso : (recoveredPresentation U f hM).Space ≃ₗᵢ[ℝ] M := by
  let P := recoveredPresentation U f hM
  letI : OrderBot R := show OrderBot P.Index from Presentation.orderBot P
  let b : R := ⟨⊥, (StepOne.stepOne U f hM).1⟩
  have hb : (⊥ : R).val = (⊥ : StepOne.Index U) := by
    have he : (⊥ : R) = b := le_antisymm bot_le (show b.val ≤ (⊥ : R).val from bot_le)
    exact congrArg Subtype.val he
  let e := StepThree.renorm (OmittedColumn.q R) (StepTwo.qJ U f hM)
    (visibleIso U f hM hb) (visible_q U f hM hb)
  exact (splitNorm R K).trans
    ((e.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ K)).trans (StepTwo.forwardIsometry U f hM))

end WithEmbedding

variable [TopologicalSpace.SeparableSpace M]

/-- The unconditional forward classification, using the elementary embedding constructed above. -/
theorem exists_presentation (hM : Theory.Models theoryY (banachModel M)) :
    ∃ P : Presentation, Nonempty (P.Space ≃ₗᵢ[ℝ] M) := by
  obtain ⟨Ω, U, ⟨f⟩⟩ := exists_analyticEmbedding hM
  exact ⟨recoveredPresentation U f hM, ⟨recoveredIso U f hM⟩⟩

/-- Theorem 3.9. See also `Presentation.isometry_iff` for uniqueness and
`Presentation.baseElementary` for the canonical inclusion. -/
theorem theorem3_9 : Theory.Models theoryY (banachModel M) ↔
    ∃ P : Presentation, Nonempty (P.Space ≃ₗᵢ[ℝ] M) := by
  constructor
  · exact exists_presentation
  · rintro ⟨P, ⟨e⟩⟩
    exact ((BanachBallPower.ballElementaryOfEquiv e).models_iff theoryY).mp P.models

end Source

section OriginalCarriers

universe u v

private theorem small_of_separable (E : Type u) [MetricSpace E] [Nonempty E]
    [TopologicalSpace.SeparableSpace E] : Small.{0} E := by
  let d := TopologicalSpace.denseSeq E
  let f (x : E) : ℕ → ℝ := fun n => dist x (d n)
  apply small_of_injective (f := f)
  intro x y h
  by_contra hne
  have hp : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨z, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (TopologicalSpace.denseRange_denseSeq E x)
    (dist x y / 3) (by positivity)
  have he : dist x (d n) = dist y (d n) := congrFun h n
  have ht := dist_triangle x (d n) y
  rw [dist_comm (d n) y, ← he] at ht
  linarith

/-- Theorem 3.9 applies to a separable Banach model in any universe by shrinking its carrier. -/
theorem exists_presentation_of_separable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (h : Theory.Models theoryY (banachModel E)) :
    ∃ P : Presentation, Nonempty (P.Space ≃ₗᵢ[ℝ] E) := by
  letI : Small.{0} E := small_of_separable E
  let e : Shrink.{0} E ≃ E := (equivShrink E).symm
  letI := e.normedAddCommGroup
  letI := e.normedSpace ℝ
  let g : Shrink.{0} E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := e.linearEquiv ℝ
      norm_map' _ := rfl }
  letI : CompleteSpace (Shrink.{0} E) := (completeSpace_congr g.isometry.isUniformEmbedding).mpr inferInstance
  letI : TopologicalSpace.SeparableSpace (Shrink.{0} E) :=
    g.symm.surjective.denseRange.separableSpace g.symm.continuous
  have hs := ((BanachBallPower.ballElementaryOfEquiv g).models_iff theoryY).mpr h
  obtain ⟨P, ⟨i⟩⟩ := exists_presentation hs
  exact ⟨P, ⟨i.trans g⟩⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transport the prescribed zero-summand inclusion to the original Banach carrier. -/
def Presentation.baseElementaryOn (P : Presentation) (e : P.Space ≃ₗᵢ[ℝ] E) :
    ElementaryEmbedding (banachModel P.Base) (banachModel E) :=
  (BanachBallPower.ballElementaryOfEquiv e).comp P.baseElementary

theorem Presentation.baseElementaryOn_apply (P : Presentation) (e : P.Space ≃ₗᵢ[ℝ] E)
    (r : ℚ≥0) (x : RationalNormBall P.Base r) :
    (P.baseElementaryOn e r x).val = e ⟨WithLp.toLp 2 (x.val.val, 0)⟩ := rfl

variable [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- Theorem 3.9 on the original separable Banach carrier, with the prescribed inclusion. -/
theorem theorem3_9_original : Theory.Models theoryY (banachModel E) ↔
    ∃ (P : Presentation) (e : P.Space ≃ₗᵢ[ℝ] E)
      (ι : ElementaryEmbedding (banachModel.{0,0} P.Base) (banachModel.{u,0} E)),
      ∀ (r : ℚ≥0) (x : RationalNormBall P.Base r),
        (ι r x).val = e ⟨WithLp.toLp 2 (x.val.val, 0)⟩ := by
  constructor
  · intro h
    obtain ⟨P, ⟨e⟩⟩ := exists_presentation_of_separable h
    exact ⟨P, e, P.baseElementaryOn e, P.baseElementaryOn_apply e⟩
  · rintro ⟨P, e, _, _⟩
    exact ((BanachBallPower.ballElementaryOfEquiv e).models_iff theoryY).mp P.models

open StepFour OrderRelativization in
/-- The isometry criterion on two original carriers in independent universes. -/
theorem isometry_iff_intrinsic
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    (hE : Theory.Models theoryY (banachModel E)) (hF : Theory.Models theoryY (banachModel F)) :
    Nonempty (E ≃ₗᵢ[ℝ] F) ↔
      Nonempty (InterpretedOrder (banachInterpretation hE) ≃[orderLanguage]
        InterpretedOrder (banachInterpretation hF)) ∧
      Cardinal.lift.{v} (kernelDimension hE) = Cardinal.lift.{u} (kernelDimension hF) := by
  have kernelCriterion :=
    @HilbertDimension.nonempty_iso_iff_lift (kernel hE) _ _ (kernelComplete hE)
      (kernel hF) _ _ (kernelComplete hF) (kernel_separable hE)
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨interpretedOrderIso hE hF e⟩,
      kernelCriterion.mp ⟨kernelIso hE hF e⟩⟩
  · rintro ⟨⟨orderIso⟩, dimensionEq⟩
    obtain ⟨kernelEquiv⟩ := kernelCriterion.mpr dimensionEq
    obtain ⟨P, ⟨p⟩⟩ := exists_presentation_of_separable hE
    obtain ⟨Q, ⟨q⟩⟩ := exists_presentation_of_separable hF
    letI : TopologicalSpace.SeparableSpace P.Space := P.space_separable
    let orderEquiv := ((interpretedOrderIso Q.models hF q).symm.comp orderIso).comp
      (interpretedOrderIso P.models hE p)
    let hilbertEquiv := ((kernelIso P.models hE p).trans kernelEquiv).trans
      (kernelIso Q.models hF q).symm
    letI := OrderPresentation.noMaxOfModelsNat P.modelsNat
    letI := OrderPresentation.noMaxOfModelsNat Q.modelsNat
    letI := OrderPresentation.succOrderOfModelsNat P.modelsNat
    letI := OrderPresentation.succOrderOfModelsNat Q.modelsNat
    obtain ⟨e⟩ := (intrinsic_isometry_iff P.modelsNat Q.modelsNat P.models Q.models).mpr
      ⟨⟨orderEquiv⟩, @HilbertDimension.dimension_eq_of_iso
        (kernel P.models) _ _ (kernelComplete P.models)
        (kernel Q.models) _ _ (kernelComplete Q.models) (kernel_separable P.models) hilbertEquiv⟩
    exact ⟨(p.symm.trans e).trans q⟩

end OriginalCarriers
end
end YTheoryNIP.Classification
