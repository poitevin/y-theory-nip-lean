import YTheoryNIP.BanachSkolem
import YTheoryNIP.OmittedInitial
import YTheoryNIP.Classification

/-! The omitted-column natural-number model is prime. -/

namespace YTheoryNIP.PrimeModel

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula Classification
open OmittedColumn NormFormula FirstOrder OrderPresentation
open scoped NNReal FirstOrder

noncomputable section

universe u v

private abbrev L := OrderRelativization.orderLanguage

abbrev PrimeSpace := StepThree.Base ℕ
private abbrev NatSum := BanachSum ℕ StepThree.ZeroHilbert

private def ballIsoElementary {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) : ContinuousLogic.ElementaryEmbedding (banachModel.{u,0} E) (banachModel.{v,0} F) :=
  standardRationalBanachBallElementaryEmbedding e.toLinearIsometry e.surjective.denseRange

theorem primeSpace_models : Theory.Models theoryY (banachModel PrimeSpace) := by
  have hN : Theory.Models theoryY (banachModel NatSum) := Lemma37.stepThree Lemma37.nat_models
  exact ((ballIsoElementary (StepThree.baseEquiv ℕ)).models_iff theoryY).mp hN

instance primeSpaceComplete : CompleteSpace PrimeSpace :=
  (completeSpace_congr (e := (StepThree.baseEquiv ℕ).toEquiv)
    (StepThree.baseEquiv ℕ).isometry.isUniformEmbedding).mp (inferInstance : CompleteSpace NatSum)

private def naturalPresentation : Presentation where
  Index := ℕ
  order := inferInstance
  countable := inferInstance
  modelsNat := Lemma37.nat_models
  Hilbert := StepThree.ZeroHilbert
  additive := inferInstance
  inner := inferInstance
  complete := inferInstance
  separable := inferInstance

private def naturalPresentationIso : naturalPresentation.Space ≃ₗᵢ[ℝ] PrimeSpace := by
  have hb : (Presentation.orderBot naturalPresentation : OrderBot ℕ) = (inferInstance : OrderBot ℕ) :=
    Subsingleton.elim _ _
  change @OmittedColumn.BanachSum ℕ _ (Presentation.orderBot naturalPresentation)
    StepThree.ZeroHilbert _ _ ≃ₗᵢ[ℝ] PrimeSpace
  rw [hb]
  exact StepThree.baseEquiv ℕ

instance primeSpaceSeparable : TopologicalSpace.SeparableSpace PrimeSpace := by
  letI := naturalPresentation.space_separable
  exact naturalPresentationIso.surjective.denseRange.separableSpace naturalPresentationIso.continuous

/-- Theorem 3.9 applies to a separable Banach model in any universe by shrinking its carrier. -/
theorem exists_presentation_of_separable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (h : Theory.Models theoryY (banachModel E)) :
    ∃ P : Presentation, Nonempty (P.Space ≃ₗᵢ[ℝ] E) :=
  Classification.exists_presentation_of_separable h

/-- The omitted-column natural model embeds elementarily into every real Banach model. -/
theorem exists_primeEmbedding {M : Type u} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] (hM : Theory.Models theoryY (banachModel M)) :
    Nonempty (ContinuousLogic.ElementaryEmbedding (banachModel.{0,0} PrimeSpace) (banachModel.{u,0} M)) := by
  let f := BanachSkolem.subspaceElementary M
  obtain ⟨P, ⟨e⟩⟩ := @exists_presentation_of_separable (BanachSkolem.subspace M) _ _
    (BanachSkolem.subspace_complete M) (BanachSkolem.subspace_separable M)
    ((f.models_iff theoryY).mpr hM)
  letI : SuccOrder P.Index := succOrderOfModelsNat P.modelsNat
  exact ⟨f.comp ((ballIsoElementary e).comp
    (P.baseElementary.comp (OmittedInitial.elementary P.modelsNat)))⟩

/-- Being a model and admitting an elementary embedding into each Banach model in universe `v`. -/
def IsPrime (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Theory.Models theoryY (banachModel E) ∧
    ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
      Theory.Models theoryY (banachModel F) →
        Nonempty (ContinuousLogic.ElementaryEmbedding (banachModel.{u,0} E) (banachModel.{v,0} F))

theorem primeSpace_isPrime : IsPrime.{0,v} PrimeSpace :=
  ⟨primeSpace_models, fun _ _ _ _ h => exists_primeEmbedding h⟩

section Uniqueness

private theorem recoverQ_map {M : Type u} {N : Type v}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup N] [NormedSpace ℝ N]
    (hM : Theory.Models theoryY (banachModel M)) (hN : Theory.Models theoryY (banachModel N))
    (f : ContinuousLogic.ElementaryEmbedding (banachModel.{u,0} M) (banachModel.{v,0} N)) (x : M) :
    recover .seminorm (StepOne.linearIsometryOfBallEmbedding f.toEmbedding x) = recover .seminorm x := by
  obtain ⟨r, hr, hx⟩ := existsBall x
  let p : RationalNormBall M r := ⟨x, hx⟩
  have he := (StepOne.quantities_along_elementary f r p).2
  change Quantity.seminorm.value (banachModel N) r (f r p) =
    Quantity.seminorm.value (banachModel M) r p at he
  rw [← recover_eq_ball .seminorm hN hr (f r p), ← recover_eq_ball .seminorm hM hr p] at he
  calc
    _ = recover .seminorm (f r p).val := congrArg (recover .seminorm)
      (StepOne.linearIsometryOfBallEmbedding_on_ball f.toEmbedding r p)
    _ = _ := he

private theorem zeroQ_natSum (h : Theory.Models theoryY (banachModel NatSum)) (x : NatSum)
    (hx : recover .seminorm x = 0) : x = 0 := by
  have hv := (StepFour.recover_q_zero_iff ℕ StepThree.ZeroHilbert h x).mp hx
  apply (AugmentedSpace.linearEquiv (sumQ ℕ StepThree.ZeroHilbert)).injective
  apply WithLp.ofLp_injective 2
  exact Prod.ext hv (Subsingleton.elim _ _)

theorem primeSpace_q_zero_iff (x : PrimeSpace) : recover .seminorm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hN : Theory.Models theoryY (banachModel NatSum) := Lemma37.stepThree Lemma37.nat_models
    let f := ballIsoElementary (StepThree.baseEquiv ℕ).symm
    let g := StepOne.linearIsometryOfBallEmbedding f.toEmbedding
    have hz : g x = 0 := zeroQ_natSum hN _ ((recoverQ_map primeSpace_models hN f x).trans hx)
    exact g.injective (hz.trans g.map_zero.symm)
  · rintro rfl
    exact recover_zero .seminorm primeSpace_models

private def hilbertIsoZero (P : Presentation)
    (h : Theory.Models theoryY (banachModel NatSum))
    (f : ContinuousLogic.ElementaryEmbedding (banachModel.{0,0} P.Space) (banachModel.{0,0} NatSum)) :
    P.Hilbert ≃ₗᵢ[ℝ] StepThree.ZeroHilbert := by
  let g := StepOne.linearIsometryOfBallEmbedding f.toEmbedding
  have hz (k : P.Hilbert) : k = 0 := by
    let x : P.Space := ⟨WithLp.toLp 2 (0, k)⟩
    letI := succOrderOfModelsNat P.modelsNat
    have hx : recover .seminorm x = 0 :=
      (StepFour.recover_q_zero_iff P.Index P.Hilbert P.models x).mpr rfl
    have he : g x = 0 := zeroQ_natSum h _ ((recoverQ_map P.models h f x).trans hx)
    exact congrArg (fun y : P.Space => y.val.snd) (g.injective (he.trans g.map_zero.symm))
  let e : P.Hilbert →ₗᵢ[ℝ] StepThree.ZeroHilbert :=
    ⟨0, fun k => by rw [hz k]; simp⟩
  exact LinearIsometryEquiv.ofSurjective e (fun k => ⟨0, Subsingleton.elim _ _⟩)

private theorem natural_surjective {I : Type} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
    (f : @FirstOrder.Language.ElementaryEmbedding L I ℕ (structureOfOrder I) (structureOfOrder ℕ)) :
    Function.Surjective f := by
  letI := structureOfOrder I
  letI := structureOfOrder ℕ
  have hsame {n : ℕ} (a : Fin n → I) : OrderPowerTypes.SameType a (f ∘ a) := by
    intro φ
    have h := f.map_boundedFormula φ (default : Empty → I) a
    unfold OrderPowerTypes.realizes
    convert h.symm using 3
  have hb : f ⊥ = 0 :=
    ((hsame (fun _ : Fin 1 => (⊥ : I))).bot_iff 0).mp rfl
  intro n
  induction n with
  | zero => exact ⟨⊥, hb⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    let b := Order.succ a
    have hx : f a ⋖ f b := ((hsame ![a,b]).covBy_iff 0 1).mp (Order.covBy_succ a)
    exact ⟨b, hx.succ_eq.symm.trans (congrArg Nat.succ ha)⟩

private def orderIsoNat (P : Presentation) (h : Theory.Models theoryY (banachModel NatSum))
    (f : ContinuousLogic.ElementaryEmbedding (banachModel.{0,0} P.Space) (banachModel.{0,0} NatSum)) :
    P.Index ≃o ℕ := by
  letI := succOrderOfModelsNat P.modelsNat
  letI := structureOfOrder P.Index
  letI := structureOfOrder ℕ
  let j := orderElementaryEmbedding (M := SecondBallModel.ofBanach P.Space P.models)
    (N := SecondBallModel.ofBanach NatSum h) f
  let a := StepFour.sumOrderIso P.Index P.Hilbert P.modelsNat P.models
  let b := StepFour.sumOrderIso ℕ StepThree.ZeroHilbert Lemma37.nat_models h
  let g := b.symm.toElementaryEmbedding.comp (j.comp a.toElementaryEmbedding)
  have hlt (i k : P.Index) : g i < g k ↔ i < k :=
    g.map_rel CellGraph.Relation.parallel ![i,k]
  exact { toEquiv := Equiv.ofBijective g ⟨g.injective, natural_surjective g⟩
          map_rel_iff' := fun {i k} => not_lt.symm.trans ((not_congr (hlt k i)).trans not_lt) }

/-- Every Banach model admitting an elementary embedding into the omitted-column model
is linearly isometric to it. -/
theorem unique_of_embedding {M : Type u} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    (f : ContinuousLogic.ElementaryEmbedding (banachModel.{u,0} M) (banachModel.{0,0} PrimeSpace)) :
    Nonempty (M ≃ₗᵢ[ℝ] PrimeSpace) := by
  letI : TopologicalSpace.SeparableSpace M :=
    (StepOne.linearIsometryOfBallEmbedding f.toEmbedding).isometry.isEmbedding.separableSpace
  have hM := (f.models_iff theoryY).mpr primeSpace_models
  obtain ⟨P, ⟨e⟩⟩ := exists_presentation_of_separable hM
  have hN : Theory.Models theoryY (banachModel NatSum) := Lemma37.stepThree Lemma37.nat_models
  let g := (ballIsoElementary (StepThree.baseEquiv ℕ).symm).comp (f.comp (ballIsoElementary e))
  exact ⟨e.symm.trans ((StepFour.relabelSum (orderIsoNat P hN g) (hilbertIsoZero P hN g)).trans
    (StepThree.baseEquiv ℕ))⟩

/-- Corollary `cor:prime`: prime Banach models are precisely the isometric copies of
the omitted-column natural-number model. The quantified target universe is arbitrary. -/
theorem isPrime_iff {M : Type u} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M] :
    IsPrime.{u,v} M ↔ Nonempty (M ≃ₗᵢ[ℝ] PrimeSpace) := by
  constructor
  · intro h
    let e : ULift.{v} PrimeSpace ≃ₗᵢ[ℝ] PrimeSpace := LinearIsometryEquiv.ulift ℝ PrimeSpace
    let g := ballIsoElementary e
    obtain ⟨f⟩ := h.2 (ULift.{v} PrimeSpace) ((g.models_iff theoryY).mpr primeSpace_models)
    exact unique_of_embedding (g.comp f)
  · rintro ⟨e⟩
    let f := ballIsoElementary e
    refine ⟨(f.models_iff theoryY).mpr primeSpace_models, ?_⟩
    intro N _ _ _ hN
    obtain ⟨g⟩ := exists_primeEmbedding hN
    exact ⟨g.comp f⟩

/-- The full concrete model has a nonzero least-column vector in the intrinsic kernel. -/
theorem no_elementaryEmbedding_full :
    ¬ Nonempty (ContinuousLogic.ElementaryEmbedding
      (banachModel.{0,0} NormFormula.HalfGraph.Y) (banachModel.{0,0} PrimeSpace)) := by
  rintro ⟨f⟩
  let e := (StepThree.fullIso ℕ).trans SuccessorInclusion.naturalCoordinates
  let i := ballIsoElementary e
  let h := ((i.models_iff theoryY).mpr (Theory.models_completeTheory concreteY))
  let g := f.comp i
  let z : BanachSum ℕ ℝ := ⟨WithLp.toLp 2 (0, 1)⟩
  have hz : recover .seminorm z = 0 := (StepFour.recover_q_zero_iff ℕ ℝ h z).mpr rfl
  let j := StepOne.linearIsometryOfBallEmbedding g.toEmbedding
  have hzero : j z = 0 :=
    (primeSpace_q_zero_iff _).mp ((recoverQ_map h primeSpace_models g z).trans hz)
  have he : z = 0 := j.injective (hzero.trans j.map_zero.symm)
  have h1 : (1 : ℝ) = 0 := congrArg (fun x : BanachSum ℕ ℝ => x.val.snd) he
  exact one_ne_zero h1

theorem full_not_prime : ¬ IsPrime.{0,v} NormFormula.HalfGraph.Y := by
  intro h
  obtain ⟨e⟩ := isPrime_iff.mp h
  exact no_elementaryEmbedding_full ⟨ballIsoElementary e⟩

end Uniqueness
end
end YTheoryNIP.PrimeModel
