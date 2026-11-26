import ContinuousLogic.ReducedProduct
import ContinuousLogic.Substructure
import Mathlib.Order.DirectedInverseSystem

/-!
# Completed directed unions of structures

Compatible isometric structure embeddings place every stage in the separated
reduced product over a tail ultrafilter. Their union is a substructure
because all finite arguments occur together at a later stage. Completing
this union gives coherent embeddings whose stage images are dense.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped NNReal Topology

universe u v w x κ

/-- A coherent directed system of structures and ordinary structure embeddings. -/
structure DirectedEmbeddingSystem (L : Signature.{u, v, w})
    (ι : Type κ) [Preorder ι] where
  model : ι → Structure.{u, v, w, x} L
  map : ∀ {i j : ι}, i ≤ j →
    Embedding (model i).toPrestructure (model j).toPrestructure
  map_self : ∀ (i : ι) (sort : L.SortType) (value : (model i).Carrier sort),
    map (i := i) (j := i) le_rfl sort value = value
  map_map : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k)
      (sort : L.SortType) (value : (model i).Carrier sort),
    map hjk sort (map hij sort value) = map (hij.trans hjk) sort value

namespace DirectedEmbeddingSystem

variable {L : Signature.{u, v, w}} {ι : Type κ}
  [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (C : DirectedEmbeddingSystem.{u, v, w, x, κ} L ι)

/-- A fixed ultrafilter extending the eventual-tail filter on the index order. -/
def tailUltrafilter (_C : DirectedEmbeddingSystem.{u, v, w, x, κ} L ι) :
    Ultrafilter ι :=
  Ultrafilter.of atTop

theorem tailUltrafilter_le_atTop :
    (tailUltrafilter C : Filter ι) ≤ atTop :=
  Ultrafilter.of_le atTop

/-- A point at stage `i`, extended arbitrarily before `i` and by the system
maps on the tail above `i`. -/
def stageRepresentative (i : ι) (sort : L.SortType)
    (value : (C.model i).Carrier sort) :
    ReducedProduct.Representative (C.tailUltrafilter) (fun j ↦ (C.model j).toPrestructure) sort :=
  by
    classical
    exact fun j ↦ if h : i ≤ j then C.map h sort value else Classical.arbitrary _

theorem stageRepresentative_eventually_eq (i : ι) (sort : L.SortType)
    (value : (C.model i).Carrier sort) :
    ∀ᶠ j in C.tailUltrafilter, ∃ h : i ≤ j,
      C.stageRepresentative i sort value j = C.map h sort value := by
  classical
  filter_upwards [(eventually_ge_atTop i).filter_mono C.tailUltrafilter_le_atTop] with j hij
  exact ⟨hij, by simp [stageRepresentative, hij]⟩

/-- The ambient separated reduced product in which all stages are realized. -/
def ambient : Structure.{u, v, w, max x κ} L :=
  ReducedProduct.reducedProduct C.tailUltrafilter
    (fun i ↦ (C.model i).toPrestructure)

/-- Representatives which agree on an eventual tail define the same point in
the separated reduced product. -/
theorem separation_mk_eq_of_eventuallyEq (sort : L.SortType)
    {left right : ReducedProduct.Representative C.tailUltrafilter
      (fun i ↦ (C.model i).toPrestructure) sort}
    (h : ∀ᶠ i in C.tailUltrafilter, left i = right i) :
    (SeparationQuotient.mk left : (C.ambient).Carrier sort) =
      SeparationQuotient.mk right := by
  apply SeparationQuotient.mk_eq_mk.mpr
  rw [Metric.inseparable_iff_nndist]
  apply le_antisymm
  · change ReducedProduct.representativeNNDist C.tailUltrafilter
      (fun i ↦ (C.model i).toPrestructure) sort left right ≤ 0
    rw [ReducedProduct.representativeNNDist]
    calc
      BoundedNNRealUltralimit.lim C.tailUltrafilter (L.metricBound sort)
          (fun i ↦ nndist (left i) (right i)) _ =
          BoundedNNRealUltralimit.lim C.tailUltrafilter (L.metricBound sort)
            (fun _ ↦ 0) (fun _ ↦ zero_le _) := by
        apply BoundedNNRealUltralimit.congr
        filter_upwards [h] with i hi
        simp [hi]
      _ = 0 := BoundedNNRealUltralimit.const C.tailUltrafilter
        (L.metricBound sort) 0 (zero_le _)
      _ ≤ 0 := le_rfl
  · exact zero_le _

/-- Stage representatives preserve the metric exactly after separation. -/
theorem nndist_stageRepresentative (i : ι) (sort : L.SortType)
    (left right : (C.model i).Carrier sort) :
    nndist (C.stageRepresentative i sort left)
        (C.stageRepresentative i sort right) = nndist left right := by
  rw [ReducedProduct.nndist_representative_eq,
    ReducedProduct.representativeNNDist]
  calc
    BoundedNNRealUltralimit.lim C.tailUltrafilter (L.metricBound sort)
        (fun j ↦ nndist (C.stageRepresentative i sort left j)
          (C.stageRepresentative i sort right j)) _ =
        BoundedNNRealUltralimit.lim C.tailUltrafilter (L.metricBound sort)
          (fun _ ↦ nndist left right) (fun _ ↦ C.model i |>.diameter_le sort left right) := by
      apply BoundedNNRealUltralimit.congr
      filter_upwards [C.stageRepresentative_eventually_eq i sort left,
        C.stageRepresentative_eventually_eq i sort right] with j hleft hright
      obtain ⟨hij, hleft⟩ := hleft
      obtain ⟨_, hright⟩ := hright
      rw [hleft, hright]
      exact (C.map hij).isometry sort |>.nndist_eq left right
    _ = nndist left right := BoundedNNRealUltralimit.const C.tailUltrafilter
      (L.metricBound sort) (nndist left right) (C.model i |>.diameter_le sort left right)

theorem stageRepresentative_function_eventually {arity : ℕ}
    {domain : Context L arity} {codomain : L.SortType}
    (i : ι) (symbol : L.Function domain codomain)
    (arguments : (C.model i).toPrestructure.Assignment domain) :
    ∀ᶠ j in C.tailUltrafilter,
      C.stageRepresentative i codomain
          ((C.model i).functionInterpretation symbol arguments) j =
        ReducedProduct.functionInterpretation C.tailUltrafilter
          (fun k ↦ (C.model k).toPrestructure) symbol
          (fun a ↦ C.stageRepresentative i (domain a) (arguments a)) j := by
  classical
  filter_upwards [(eventually_ge_atTop i).filter_mono C.tailUltrafilter_le_atTop] with j hij
  change C.stageRepresentative i codomain
      ((C.model i).functionInterpretation symbol arguments) j =
    (C.model j).functionInterpretation symbol
      (ReducedProduct.coordinateAssignment C.tailUltrafilter
        (fun k ↦ (C.model k).toPrestructure)
        (fun a ↦ C.stageRepresentative i (domain a) (arguments a)) j)
  rw [show C.stageRepresentative i codomain
      ((C.model i).functionInterpretation symbol arguments) j =
      C.map hij codomain ((C.model i).functionInterpretation symbol arguments) by
    simp [stageRepresentative, hij],
    (C.map hij).map_function]
  apply congrArg ((C.model j).functionInterpretation symbol)
  funext a
  simp [ReducedProduct.coordinateAssignment, stageRepresentative, hij]

theorem stageRepresentative_predicate_eventually {arity : ℕ}
    {domain : Context L arity} (i : ι) (symbol : L.Predicate domain)
    (arguments : (C.model i).toPrestructure.Assignment domain) :
    ∀ᶠ j in C.tailUltrafilter,
      (C.model j).predicateInterpretation symbol
          (ReducedProduct.coordinateAssignment C.tailUltrafilter
            (fun k ↦ (C.model k).toPrestructure)
            (fun a ↦ C.stageRepresentative i (domain a) (arguments a)) j) =
        (C.model i).predicateInterpretation symbol arguments := by
  classical
  filter_upwards [(eventually_ge_atTop i).filter_mono C.tailUltrafilter_le_atTop] with j hij
  have hmap := (C.map hij).map_predicate symbol arguments
  calc
    _ = (C.model j).predicateInterpretation symbol
        (fun a ↦ C.map hij (domain a) (arguments a)) := by
      apply congrArg ((C.model j).predicateInterpretation symbol)
      funext a
      simp [ReducedProduct.coordinateAssignment, stageRepresentative, hij]
    _ = _ := hmap.symm

/-- The canonical exact embedding of a stage into the separated reduced
product realization. -/
def stageEmbedding (i : ι) :
    Embedding (C.model i).toPrestructure C.ambient.toPrestructure where
  toFun := fun sort value ↦ SeparationQuotient.mk
    (C.stageRepresentative i sort value)
  isometry := by
    intro sort
    rw [isometry_iff_nndist_eq]
    intro left right
    change nndist (SeparationQuotient.mk (C.stageRepresentative i sort left))
        (SeparationQuotient.mk (C.stageRepresentative i sort right)) = _
    rw [show nndist (SeparationQuotient.mk (C.stageRepresentative i sort left))
        (SeparationQuotient.mk (C.stageRepresentative i sort right)) =
        nndist (C.stageRepresentative i sort left)
          (C.stageRepresentative i sort right) by
      apply NNReal.eq
      exact SeparationQuotient.dist_mk _ _]
    exact C.nndist_stageRepresentative i sort left right
  map_function := by
    intro arity domain codomain symbol arguments
    let rawArguments : (ReducedProduct.rawPrestructure C.tailUltrafilter
        (fun j ↦ (C.model j).toPrestructure)).Assignment domain :=
      fun a ↦ C.stageRepresentative i (domain a) (arguments a)
    change SeparationQuotient.mk
        (C.stageRepresentative i codomain
          ((C.model i).functionInterpretation symbol arguments)) =
      (ReducedProduct.rawPrestructure C.tailUltrafilter
        (fun j ↦ (C.model j).toPrestructure)).separation.functionInterpretation
          symbol ((ReducedProduct.rawPrestructure C.tailUltrafilter
            (fun j ↦ (C.model j).toPrestructure)).toSeparatedAssignment rawArguments)
    rw [(ReducedProduct.rawPrestructure C.tailUltrafilter
      (fun j ↦ (C.model j).toPrestructure)).separation_function_toSeparatedAssignment]
    exact C.separation_mk_eq_of_eventuallyEq codomain
      (C.stageRepresentative_function_eventually i symbol arguments)
  map_predicate := by
    intro arity domain symbol arguments
    let rawArguments : (ReducedProduct.rawPrestructure C.tailUltrafilter
        (fun j ↦ (C.model j).toPrestructure)).Assignment domain :=
      fun a ↦ C.stageRepresentative i (domain a) (arguments a)
    change (C.model i).predicateInterpretation symbol arguments =
      (ReducedProduct.rawPrestructure C.tailUltrafilter
        (fun j ↦ (C.model j).toPrestructure)).separation.predicateInterpretation
          symbol ((ReducedProduct.rawPrestructure C.tailUltrafilter
            (fun j ↦ (C.model j).toPrestructure)).toSeparatedAssignment rawArguments)
    rw [(ReducedProduct.rawPrestructure C.tailUltrafilter
      (fun j ↦ (C.model j).toPrestructure)).separation_predicate_toSeparatedAssignment]
    change _ = TruthValue.ultralimit C.tailUltrafilter (fun j ↦
      (C.model j).predicateInterpretation symbol
        (ReducedProduct.coordinateAssignment C.tailUltrafilter
          (fun k ↦ (C.model k).toPrestructure)
          (fun a ↦ C.stageRepresentative i (domain a) (arguments a)) j))
    symm
    calc
      _ = TruthValue.ultralimit C.tailUltrafilter (fun _ ↦
          (C.model i).predicateInterpretation symbol arguments) := by
        apply Ultralimit.congr
        exact C.stageRepresentative_predicate_eventually i symbol arguments
      _ = _ := Ultralimit.const C.tailUltrafilter _

theorem stageRepresentative_map_eventually {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    ∀ᶠ k in C.tailUltrafilter,
      C.stageRepresentative j sort (C.map hij sort value) k =
        C.stageRepresentative i sort value k := by
  classical
  filter_upwards [(eventually_ge_atTop j).filter_mono C.tailUltrafilter_le_atTop] with k hjk
  have hik : i ≤ k := hij.trans hjk
  simp only [stageRepresentative, dif_pos hjk, dif_pos hik]
  exact C.map_map hij hjk sort value

/-- The stage embeddings commute with the transition maps. -/
theorem stageEmbedding_map {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    C.stageEmbedding j sort (C.map hij sort value) =
      C.stageEmbedding i sort value := by
  exact C.separation_mk_eq_of_eventuallyEq sort
    (C.stageRepresentative_map_eventually hij sort value)

/-- The sortwise union of the stage images in the ambient reduced product. -/
def stageCarrier (sort : L.SortType) : Set (C.ambient.Carrier sort) :=
  {value | ∃ (i : ι) (source : (C.model i).Carrier sort),
    C.stageEmbedding i sort source = value}

/-- The union of the coherent stage images is a substructure of the ambient
reduced product. -/
def unionSubstructure : Substructure C.ambient.toPrestructure where
  carrier := C.stageCarrier
  carrier_nonempty := by
    intro sort
    let i : ι := Classical.arbitrary ι
    let value : (C.model i).Carrier sort := Classical.arbitrary _
    exact ⟨C.stageEmbedding i sort value, ⟨i, value, rfl⟩⟩
  function_mem := by
    classical
    intro arity domain codomain symbol arguments
    choose stage source hsource using fun a ↦ (arguments a).property
    obtain ⟨k, hk⟩ := Finite.bddAbove_range stage
    have hstage : ∀ a, stage a ≤ k := fun a ↦ hk ⟨a, rfl⟩
    let atK : (C.model k).toPrestructure.Assignment domain :=
      fun a ↦ C.map (hstage a) (domain a) (source a)
    refine ⟨k, (C.model k).functionInterpretation symbol atK, ?_⟩
    rw [(C.stageEmbedding k).map_function]
    apply congrArg (C.ambient.functionInterpretation symbol)
    funext a
    exact (C.stageEmbedding_map (hstage a) (domain a) (source a)).trans (hsource a)

/-- Every finite assignment from the union is already contained in one stage
image. -/
theorem exists_stage_assignment {arity : ℕ} {domain : Context L arity}
    (assignment : C.unionSubstructure.toPrestructure.Assignment domain) :
    ∃ (k : ι) (source : (C.model k).toPrestructure.Assignment domain),
      C.unionSubstructure.inclusion.mapAssignment assignment =
        (C.stageEmbedding k).mapAssignment source := by
  classical
  choose stage point hpoint using fun a ↦ (assignment a).property
  obtain ⟨k, hk⟩ := Finite.bddAbove_range stage
  have hstage : ∀ a, stage a ≤ k := fun a ↦ hk ⟨a, rfl⟩
  let source : (C.model k).toPrestructure.Assignment domain :=
    fun a ↦ C.map (hstage a) (domain a) (point a)
  refine ⟨k, source, ?_⟩
  funext a
  exact ((C.stageEmbedding_map (hstage a) (domain a) (point a)).trans
    (hpoint a)).symm

/-- A stage embedding with codomain restricted to the union. -/
def stageEmbeddingToUnion (i : ι) :
    Embedding (C.model i).toPrestructure C.unionSubstructure.toPrestructure where
  toFun := fun sort value ↦
    ⟨C.stageEmbedding i sort value, ⟨i, value, rfl⟩⟩
  isometry := by
    intro sort
    rw [isometry_iff_nndist_eq]
    intro left right
    exact (C.stageEmbedding i).isometry sort |>.nndist_eq left right
  map_function := by
    intro arity domain codomain symbol arguments
    apply Subtype.ext
    exact (C.stageEmbedding i).map_function symbol arguments
  map_predicate := by
    intro arity domain symbol arguments
    exact (C.stageEmbedding i).map_predicate symbol arguments

/-- The restricted stage embeddings retain the transition compatibility. -/
theorem stageEmbeddingToUnion_map {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    C.stageEmbeddingToUnion j sort (C.map hij sort value) =
      C.stageEmbeddingToUnion i sort value := by
  apply Subtype.ext
  exact C.stageEmbedding_map hij sort value

/-- Complete the sortwise union of the stage images. -/
def completedUnion : Structure L :=
  C.unionSubstructure.toPrestructure.completion

instance completedUnion_completeSpace (sort : L.SortType) :
    CompleteSpace (C.completedUnion.Carrier sort) :=
  show CompleteSpace
    (C.unionSubstructure.toPrestructure.CompletedCarrier sort) from inferInstance

/-- A finite tuple in the raw union comes from one stage. -/
theorem exists_stageAssignment {arity : ℕ} {domain : Context L arity}
    (a : C.unionSubstructure.toPrestructure.Assignment domain) :
    ∃ (i : ι) (b : (C.model i).toPrestructure.Assignment domain),
      (C.stageEmbeddingToUnion i).mapAssignment b = a := by
  obtain ⟨i, b, eq⟩ := C.exists_stage_assignment a
  refine ⟨i, b, funext fun j ↦ Subtype.ext ?_⟩
  exact (congrFun eq j).symm

/-- The canonical embedding of the raw union in its completion. -/
def unionCompletionEmbedding :
    Embedding C.unionSubstructure.toPrestructure C.completedUnion.toPrestructure :=
  C.unionSubstructure.toPrestructure.completionEmbedding

/-- A stage embeds into the completed union by first entering the raw union. -/
def stageEmbeddingToCompletedUnion (i : ι) :
    Embedding (C.model i).toPrestructure C.completedUnion.toPrestructure :=
  C.unionCompletionEmbedding.comp (C.stageEmbeddingToUnion i)

/-- The completed union embeddings agree with the transition maps. -/
theorem stageEmbeddingToCompletedUnion_map {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    C.stageEmbeddingToCompletedUnion j sort (C.map hij sort value) =
      C.stageEmbeddingToCompletedUnion i sort value :=
  congrArg (C.unionCompletionEmbedding sort) (C.stageEmbeddingToUnion_map hij sort value)

/-- Tuples coming from individual stages are dense among all finite tuples
in the completed union. This approximates all coordinates in one stage. -/
theorem dense_stageAssignments {arity : ℕ} (domain : Context L arity) :
    Dense {a : C.completedUnion.toPrestructure.Assignment domain |
      ∃ (i : ι) (b : (C.model i).toPrestructure.Assignment domain),
        (C.stageEmbeddingToCompletedUnion i).mapAssignment b = a} := by
  apply (C.unionSubstructure.toPrestructure.denseRange_toCompletedAssignment
    (Γ := domain)).mono
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, b, hb⟩ := C.exists_stageAssignment a
  refine ⟨i, b, ?_⟩
  change C.unionCompletionEmbedding.mapAssignment
      ((C.stageEmbeddingToUnion i).mapAssignment b) =
    C.unionCompletionEmbedding.mapAssignment a
  rw [hb]

end DirectedEmbeddingSystem

end

end ContinuousLogic
