import YTheoryNIP.AuxiliaryBallReducedProduct
import YTheoryNIP.AuxiliaryBanachTranslation
import ContinuousLogic.Types.Theory

/-! The interpreted Banach-ball structures commute with completed ultraproducts. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic Filter Set
open scoped NNReal Topology

noncomputable section

theorem modelBallMetric_complete (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) [CompleteSpace (M.Carrier (some R))] :
    @CompleteSpace (ModelBall M R) (modelBallMetric M hM R).toUniformSpace := by
  let N := modelBallMetric M hM R
  apply @Metric.complete_of_cauchySeq_tendsto _ N
  intro s hs
  have hs' : CauchySeq (fun n => (s n).val) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := (@Metric.cauchySeq_iff _ _ N _ _ s).mp hs ε hε
    exact ⟨k,fun n hn m hm => (augmentedDist_comparison M hM R (s n).val (s m).val).1.trans_lt
      (hk n hn m hm)⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hs'
  have hx0 : rawExcess M R x = 0 := by
    have ht := (rawExcess_continuous M R).continuousAt.tendsto.comp hx
    have hzero (n : ℕ) : rawExcess M R (s n).val = 0 := (s n).property
    simp only [Function.comp_def,hzero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨⟨x,hx0⟩,?_⟩
  apply (@Metric.tendsto_atTop _ _ N _ _ s _).mpr
  intro ε hε
  have h3 : 0 < Real.sqrt 3 := by positivity
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp hx _ (div_pos hε h3)
  refine ⟨k,fun n hn => (augmentedDist_comparison M hM R (s n).val x).2.trans_lt ?_⟩
  rw [mul_comm (Real.sqrt 3),← lt_div_iff₀ h3]
  exact hk n hn

universe u v

variable {Ω : Type v} (U : Ultrafilter Ω) (P : Ω → CompletePresentation.{u})

abbrev factorAux (i : Ω) := (P i).aux
abbrev factorBanach (i : Ω) := (P i).Banach

def productPresentation : CompletePresentation.{max u v} where
  aux := auxiliaryProduct U (factorAux P)
  modelsY := Theory.models_completedReducedProduct U (factorAux P) (fun i => (P i).modelsY)
  complete R := inferInstanceAs (CompleteSpace
    ((ReducedProduct.completedReducedProduct U (factorAux P)).Carrier (some R)))

private def productBanachStructure : Structure banachLanguage :=
  modelBanachStructure (ReducedProduct.completedReducedProduct U (factorAux P))
    (productPresentation U P).modelsY (productPresentation U P).complete

private abbrev rawBanachProduct := ReducedProduct.rawPrestructure U (factorBanach P)
private abbrev targetBanach := (productPresentation U P).Banach

/-- The map on representatives preserves the augmented metrics and the
original rational operations. -/
def rawInterpretedEmbedding : Embedding (rawBanachProduct U P) (targetBanach U P) where
  toFun := modelBallClass U (factorAux P)
  isometry := by
    intro R
    apply Isometry.of_dist_eq
    intro x y
    have h := tendsto_modelBallClass_augmentedDist U (factorAux P) R x y
    have h' := continuous_subtype_val.continuousAt.tendsto.comp
      (ReducedProduct.tendsto_coordinateNNDist U (factorBanach P) R x y)
    have ht : Tendsto (fun i => augmentedDist (P i).aux R (x i).val (y i).val) U
        (𝓝 (dist x y)) := h'
    exact tendsto_nhds_unique h ht
  map_function := by
    intro n Γ R f a
    apply Subtype.ext
    exact (ReducedProduct.rawPrestructure U (factorAux P)).completionEmbedding.map_function
      (.hilbert f) (fun i j => (a i j).val)
  map_predicate := nofun

private theorem dense_rawInterpreted (R : ℚ≥0) :
    DenseRange (rawInterpretedEmbedding U P R) :=
  denseRange_modelBallClass_augmented U (factorAux P) R (fun i => (P i).modelsY)
    (productPresentation U P).modelsY

/-- A sortwise complete structure is isomorphic to its metric completion. -/
def completionIsoComplete {L : Signature} (N : Structure L)
    (hC : ∀ s, CompleteSpace (N.toPrestructure.Carrier s)) :
    Isomorphism N.toPrestructure N.toPrestructure.completion.toPrestructure where
  toEmbedding := N.toPrestructure.completionEmbedding
  bijective := by
    intro s
    refine ⟨N.toPrestructure.completionEmbedding.injective s,?_⟩
    letI := hC s
    have hc := (N.toPrestructure.toCompletedCarrier_isometry s).isUniformInducing.isComplete_range.isClosed
    intro z
    have hz := N.toPrestructure.denseRange_toCompletedCarrier s z
    rw [hc.closure_eq] at hz
    exact hz

/-- Interpreting the completed auxiliary ultraproduct gives exactly the
completed ultraproduct of the interpreted Banach-ball structures. -/
def interpretedUltraproductIso :
    Isomorphism (ReducedProduct.completedReducedProduct U (factorBanach P)).toPrestructure
      (targetBanach U P) := by
  let g := rawInterpretedEmbedding U P
  let N := productBanachStructure U P
  let i := completionIsoComplete N (fun R => modelBallMetric_complete
    (productPresentation U P).aux (productPresentation U P).modelsY R)
  refine i.symm.comp { toEmbedding := g.completion, bijective := ?_ }
  intro R
  refine ⟨(g.completionMapCarrier_isometry R).injective,?_⟩
  have hc := (g.completionMapCarrier_isometry R).isUniformInducing.isComplete_range.isClosed
  have hd := ((targetBanach U P).denseRange_toCompletedCarrier R).comp
    (dense_rawInterpreted U P R) ((targetBanach U P).toCompletedCarrier_isometry R).continuous
  intro z
  have hz := hd z
  apply (show closure (range (g.completionMapCarrier R)) ⊆ _ from hc.closure_subset_iff.mpr subset_rfl)
  apply closure_mono _ hz
  rintro _ ⟨x,rfl⟩
  exact ⟨(rawBanachProduct U P).toCompletedCarrier R x,g.completionMapCarrier_toCompletedCarrier R x⟩

/-- On representatives the comparison is induced by the original
inclusions of the zero sets into their Hilbert balls. -/
@[simp] theorem interpretedUltraproductIso_apply_rep (R : ℚ≥0)
    (x : (i : Ω) → ModelBall (P i).aux R) :
    interpretedUltraproductIso U P R ((rawBanachProduct U P).toCompletedCarrier R x) =
      modelBallClass U (factorAux P) R x := by
  let g := rawInterpretedEmbedding U P
  let N := productBanachStructure U P
  let i := completionIsoComplete N (fun R => modelBallMetric_complete
    (productPresentation U P).aux (productPresentation U P).modelsY R)
  change (i.toEquiv R).symm (g.completionMapCarrier R
    ((rawBanachProduct U P).toCompletedCarrier R x)) = _
  rw [g.completionMapCarrier_toCompletedCarrier]
  exact (i.toEquiv R).symm_apply_apply (g R x)

end
end YTheoryNIP.AuxiliaryLanguage
