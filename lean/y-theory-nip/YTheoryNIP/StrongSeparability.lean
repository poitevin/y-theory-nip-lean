import YTheoryNIP.NormTypeEnvelope
import YTheoryNIP.NormTypeSeparation

/-! Strong separability and the order of the noninitial blocks. -/

namespace YTheoryNIP.StrongSeparability

open BoundedNormTypes ScatteredOrders NormTypeSeparation
open IndexBlocks NormFormula Set
open scoped NNReal Cardinal

noncomputable section

private theorem not_separable_of_separated {X : Type} [MetricSpace X] (v : ℝ → X)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ t u, t ≠ u → ε ≤ dist (v t) (v u)) :
    ¬ TopologicalSpace.SeparableSpace X := by
  intro hs
  letI := hs
  let U (t : ℝ) := Metric.ball (v t) (ε / 2)
  have hd : Pairwise (fun t u => Disjoint (U t) (U u)) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht := Metric.mem_ball.mp hx
    have hu := Metric.mem_ball.mp hy
    linarith [dist_triangle_left (v t) (v u) x, h t u htu]
  exact not_countable (hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun t => ⟨v t,Metric.mem_ball_self (by positivity)⟩))

variable (P : Classification.Presentation)

/-- The uniform norm-type space is separable exactly when the block order is scattered. -/
theorem strong_types_criterion :
    TopologicalSpace.SeparableSpace (Types P.Space) ↔
      Scattered (NoninitialBlocks P.Index) := by
  constructor
  · intro hs
    refine ⟨fun e => ?_⟩
    have hI : ¬ Scattered P.Index := fun hi => (scattered_blocks_iff.mpr hi).false e
    have hcopy : Nonempty (ℚ ↪o P.Index) := by
      by_contra h
      exact hI ⟨fun e => h ⟨e⟩⟩
    obtain ⟨f⟩ := hcopy
    apply not_separable_of_separated (cutType (K := P.Hilbert) f) separation_pos ?_ hs
    intro t u htu
    rcases lt_or_gt_of_ne htu with h | h
    · exact cutType_separated f h
    · rw [dist_comm]
      exact cutType_separated f h
  · intro h
    letI := scattered_iff_countable_cuts.mp h
    exact NormTypeEnvelope.separable_types P

/-- The equivalent order criteria in part (b). -/
theorem strong_types_orders :
    (Scattered (NoninitialBlocks P.Index) ↔ Scattered P.Index) ∧
    (Scattered (NoninitialBlocks P.Index) ↔ Countable (LowerSet (NoninitialBlocks P.Index))) :=
  ⟨scattered_blocks_iff, scattered_iff_countable_cuts⟩

/-- Part (c), with the family indexed by the reals, of cardinality continuum. -/
theorem strong_types_separation (e : ℚ ↪o NoninitialBlocks P.Index) :
    ∃ v : ℝ ↪ Types P.Space,
      (∀ t u, t ≠ u → Real.sqrt 3 - Real.sqrt (3/2) ≤ dist (v t) (v u)) ∧
      #(Set.range v) = 𝔠 := by
  have hI : ¬ Scattered P.Index := fun hi => (scattered_blocks_iff.mpr hi).false e
  have hcopy : Nonempty (ℚ ↪o P.Index) := by
    by_contra h
    exact hI ⟨fun e => h ⟨e⟩⟩
  obtain ⟨f⟩ := hcopy
  let v : ℝ ↪ Types P.Space := ⟨cutType f,cutType_injective f⟩
  refine ⟨v,?_,?_⟩
  · intro t u htu
    rcases lt_or_gt_of_ne htu with h | h
    · exact cutType_separated f h
    · rw [dist_comm]
      exact cutType_separated f h
  · rw [Cardinal.mk_range_eq (⇑v) v.injective, Cardinal.mk_real]

open ContinuousLogic IntrinsicFormula

/-- The criterion on the original carrier of a classified presentation. -/
theorem strong_types_criterion_of_isometry {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (e : P.Space ≃ₗᵢ[ℝ] M) :
    TopologicalSpace.SeparableSpace (Types M) ↔ Scattered (NoninitialBlocks P.Index) := by
  let E := typesIso e
  constructor
  · intro h
    letI := h
    exact (strong_types_criterion P).mp (E.surjective.denseRange.separableSpace E.continuous)
  · intro h
    letI := (strong_types_criterion P).mpr h
    exact E.symm.surjective.denseRange.separableSpace E.symm.continuous

/-- The separated continuum family on the original carrier. -/
theorem strong_types_separation_of_isometry {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (e : P.Space ≃ₗᵢ[ℝ] M)
    (j : ℚ ↪o NoninitialBlocks P.Index) :
    ∃ v : ℝ ↪ Types M,
      (∀ t u, t ≠ u → Real.sqrt 3 - Real.sqrt (3/2) ≤ dist (v t) (v u)) ∧
      #(Set.range v) = 𝔠 := by
  obtain ⟨v, hv, _⟩ := strong_types_separation P j
  let E := typesIso e.symm
  let w := v.trans E.toEquiv.toEmbedding
  refine ⟨w, ?_, ?_⟩
  · intro t u h
    change _ ≤ dist (E (v t)) (E (v u))
    rw [E.isometry.dist_eq]
    exact hv t u h
  · simpa only [Cardinal.lift_uzero, Cardinal.mk_real, Cardinal.lift_continuum] using
      (Cardinal.mk_range_eq_of_injective w.injective)

/-- The criterion for a separable model stated directly on its Banach carrier. -/
theorem strong_types_classified {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
    (hM : Theory.Models theoryY (banachModel M)) :
    ∃ (Q : Classification.Presentation) (_ : Q.Space ≃ₗᵢ[ℝ] M),
      TopologicalSpace.SeparableSpace (Types M) ↔ Scattered (NoninitialBlocks Q.Index) := by
  obtain ⟨Q, ⟨e⟩⟩ := PrimeModel.exists_presentation_of_separable hM
  exact ⟨Q, e, strong_types_criterion_of_isometry Q e⟩

section Coordinates

open OrderPresentation OmittedColumn
open scoped FirstOrder

variable {I K : Type*} [LinearOrder I] [OrderBot I] [Countable I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

private theorem coordinate_presentation (hI : ModelsNat I) :
    ∃ Q : Classification.Presentation,
      Nonempty ((Q.Index ≃o I) × (Q.Space ≃ₗᵢ[ℝ] BanachSum I K)) := by
  let J := Shrink.{0} I
  let e : J ≃ I := (equivShrink.{0} I).symm
  letI : LinearOrder J := LinearOrder.lift' e e.injective
  let i : J ≃o I := { toEquiv := e, map_rel_iff' := Iff.rfl }
  letI : Countable J := e.injective.countable
  letI := structureOfOrder I
  letI := structureOfOrder J
  have hJ : ModelsNat J := by
    refine ⟨fun φ hφ => ?_⟩
    exact ((ElementaryCellMap.orderStructureIso i).toElementaryEmbedding.map_sentence φ).mpr
      (hI.realize_of_mem φ hφ)
  let f := HilbertCoordinates.separableIsometry (H := K)
  let H := LinearMap.range f.toLinearMap
  let k : K ≃ₗᵢ[ℝ] H := f.equivRange
  have hComplete : CompleteSpace (↥H) := k.toIsometryEquiv.completeSpace_iff.mp inferInstance
  have hSeparable : TopologicalSpace.SeparableSpace (↥H) :=
    k.surjective.denseRange.separableSpace k.continuous
  let Q : Classification.Presentation := {
    Index := J
    order := inferInstance
    countable := inferInstance
    modelsNat := hJ
    Hilbert := H
    additive := inferInstance
    inner := inferInstance
    complete := hComplete
    separable := hSeparable }
  letI : OrderBot Q.Index := Q.orderBot
  exact ⟨Q, ⟨i, StepFour.relabelSum (I := Q.Index) (K := Q.Hilbert) i k.symm⟩⟩

/-- All three conclusions of the strong-separability theorem on the given
coordinate carrier, with independent universes for the order and Hilbert summand. -/
theorem strong_types_coordinates (hI : ModelsNat I) :
    (TopologicalSpace.SeparableSpace (Types (BanachSum I K)) ↔ Scattered (NoninitialBlocks I)) ∧
    (Scattered (NoninitialBlocks I) ↔ Scattered I) ∧
    (Scattered (NoninitialBlocks I) ↔ Countable (LowerSet (NoninitialBlocks I))) ∧
    ((ℚ ↪o NoninitialBlocks I) → ∃ v : ℝ ↪ Types (BanachSum I K),
      (∀ t u, t ≠ u → Real.sqrt 3 - Real.sqrt (3/2) ≤ dist (v t) (v u)) ∧
      #(Set.range v) = 𝔠) := by
  obtain ⟨Q, ⟨i, e⟩⟩ := coordinate_presentation (K := K) hI
  let b := SpectrumOrders.noninitialBlocksCongr i
  have hb : Scattered (NoninitialBlocks Q.Index) ↔ Scattered (NoninitialBlocks I) :=
    ⟨fun hs => ⟨fun j => hs.false (j.trans b.symm.toOrderEmbedding)⟩,
      fun hs => ⟨fun j => hs.false (j.trans b.toOrderEmbedding)⟩⟩
  exact ⟨(strong_types_criterion_of_isometry Q e).trans hb,
    scattered_blocks_iff, scattered_iff_countable_cuts,
    fun j => strong_types_separation_of_isometry Q e (j.trans b.symm.toOrderEmbedding)⟩

end Coordinates

section Examples

open OrderPresentation OmittedColumn

private def natPresentation : Classification.Presentation where
  Index := ℕ
  order := inferInstance
  countable := inferInstance
  modelsNat := Lemma37.nat_models
  Hilbert := ℝ
  additive := inferInstance
  inner := inferInstance
  complete := inferInstance
  separable := inferInstance

private theorem nat_blocks_empty : IsEmpty (NoninitialBlocks ℕ) := by
  refine ⟨fun b => ?_⟩
  obtain ⟨n,hn⟩ := blockOf_surjective b.val
  have hiterate (m : ℕ) : Order.succ^[m] (⊥ : ℕ) = m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih]; rfl
  have hi : blockOf n = blockOf (⊥ : ℕ) :=
    (initial_iff_succ_iterate _).mpr ⟨n,hiterate n⟩
  exact b.property.ne (hi.symm.trans hn)

/-- The original concrete space has strongly separable bounded norm types. -/
theorem concrete_strong : TopologicalSpace.SeparableSpace (Types NormFormula.HalfGraph.Y) := by
  let P := natPresentation
  have hb : (Classification.Presentation.orderBot P : OrderBot ℕ) = (inferInstance : OrderBot ℕ) :=
    Subsingleton.elim _ _
  have h : Scattered (NoninitialBlocks P.Index) := by
    change @Scattered (@NoninitialBlocks ℕ _ (Classification.Presentation.orderBot P)) _
    rw [hb]
    exact ⟨fun f => nat_blocks_empty.false (f 0)⟩
  letI := (strong_types_criterion P).mpr h
  have e : P.Space ≃ₗᵢ[ℝ] NormFormula.HalfGraph.Y := by
    change @BanachSum ℕ _ (Classification.Presentation.orderBot P) ℝ _ _ ≃ₗᵢ[ℝ] _
    rw [hb]
    exact (StepThree.fullIso ℕ).trans SuccessorInclusion.naturalCoordinates
  let E := typesIso e
  exact E.symm.surjective.denseRange.separableSpace E.symm.continuous

private def rationalPresentation : Classification.Presentation where
  Index := SpectrumOrders.SumOrder ℚ
  order := inferInstance
  countable := inferInstanceAs (Countable (ℕ ⊕ (ℚ × ℤ)))
  modelsNat := SpectrumOrders.sum_modelsNat ℚ
  Hilbert := ℝ
  additive := inferInstance
  inner := inferInstance
  complete := inferInstance
  separable := inferInstance

/-- A separable elementary extension of the original model with a continuum
of norm types separated by the stated bound. -/
theorem concrete_exists_separated_extension :
    ∃ (P : Classification.Presentation) (_ : ElementaryEmbedding concreteY (banachModel.{0,0} P.Space))
      (v : ℝ ↪ Types P.Space),
      (∀ t u, t ≠ u → Real.sqrt 3 - Real.sqrt (3/2) ≤ dist (v t) (v u)) ∧
      #(Set.range v) = 𝔠 := by
  let J := SpectrumOrders.SumOrder ℚ
  letI : Countable J := inferInstanceAs (Countable (ℕ ⊕ (ℚ × ℤ)))
  let P := rationalPresentation
  have hb : (Classification.Presentation.orderBot P : OrderBot J) = (inferInstance : OrderBot J) :=
    Subsingleton.elim _ _
  have f : ElementaryEmbedding concreteY (banachModel.{0,0} P.Space) := by
    change ElementaryEmbedding concreteY
      (banachModel.{0,0} (@BanachSum J _ (Classification.Presentation.orderBot P) ℝ _ _))
    rw [hb]
    exact (BanachBallPower.ballElementaryOfEquiv (StepThree.fullIso J).symm).comp
      (InitialCoordinateEmbedding.concreteElementary (SpectrumOrders.sum_modelsNat ℚ))
  have e : ℚ ↪o NoninitialBlocks P.Index := by
    change ℚ ↪o @NoninitialBlocks J _ (Classification.Presentation.orderBot P)
    rw [hb]
    exact (SpectrumOrders.blockOrderOfSum ℚ).toOrderEmbedding
  obtain ⟨v,hv,hcard⟩ := strong_types_separation P e
  exact ⟨P,f,v,hv,hcard⟩

end Examples
end
end YTheoryNIP.StrongSeparability
