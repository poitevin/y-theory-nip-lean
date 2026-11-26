import ContinuousLogic.Los
import ContinuousLogic.DirectedUnions
import ContinuousLogic.Elementary.TarskiVaught
import Mathlib.Order.DirectedInverseSystem

/-!
# Elementary directed systems and their completed unions

The structural union is constructed in `ContinuousLogic.DirectedUnions`.
For elementary transitions, Łoś makes each stage embedding elementary,
and Tarski--Vaught makes the union elementary in the ambient reduced product.
The metric completion therefore receives elementary embeddings.  This realizes BBHU
Definition 7.1 and Proposition 7.2 without assuming that a set-theoretic union
is already complete.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped NNReal Topology

universe u v w x κ

/-- A coherent directed system of structures and elementary embeddings. -/
structure ElementaryDirectedSystem (L : Signature.{u, v, w})
    (ι : Type κ) [Preorder ι] where
  model : ι → Structure.{u, v, w, x} L
  map : ∀ {i j : ι}, i ≤ j →
    ElementaryEmbedding (model i).toPrestructure (model j).toPrestructure
  map_self : ∀ (i : ι) (sort : L.SortType) (value : (model i).Carrier sort),
    map (i := i) (j := i) le_rfl sort value = value
  map_map : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k)
      (sort : L.SortType) (value : (model i).Carrier sort),
    map hjk sort (map hij sort value) = map (hij.trans hjk) sort value

namespace ElementaryDirectedSystem

/-- Forget preservation of quantified formulas in the transition maps. -/
def toDirectedEmbeddingSystem {L : Signature.{u, v, w}} {ι : Type κ} [Preorder ι]
    (C : ElementaryDirectedSystem.{u, v, w, x, κ} L ι) :
    DirectedEmbeddingSystem.{u, v, w, x, κ} L ι where
  model := C.model
  map h := (C.map h).toEmbedding
  map_self := C.map_self
  map_map := C.map_map

variable {L : Signature.{u, v, w}} {ι : Type κ}
  [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (C : ElementaryDirectedSystem.{u, v, w, x, κ} L ι)

/-- A fixed ultrafilter extending the eventual-tail filter on the index order. -/
def tailUltrafilter (_C : ElementaryDirectedSystem.{u, v, w, x, κ} L ι) :
    Ultrafilter ι :=
  _C.toDirectedEmbeddingSystem.tailUltrafilter

theorem tailUltrafilter_le_atTop :
    (tailUltrafilter C : Filter ι) ≤ atTop :=
  C.toDirectedEmbeddingSystem.tailUltrafilter_le_atTop

/-- A point at stage `i`, extended arbitrarily before `i` and by the system
maps on the tail above `i`. -/
def stageRepresentative (i : ι) (sort : L.SortType)
    (value : (C.model i).Carrier sort) :
    ReducedProduct.Representative (C.tailUltrafilter) (fun j ↦ (C.model j).toPrestructure) sort :=
  C.toDirectedEmbeddingSystem.stageRepresentative i sort value

theorem stageRepresentative_eventually_eq (i : ι) (sort : L.SortType)
    (value : (C.model i).Carrier sort) :
    ∀ᶠ j in C.tailUltrafilter, ∃ h : i ≤ j,
      C.stageRepresentative i sort value j = C.map h sort value :=
  C.toDirectedEmbeddingSystem.stageRepresentative_eventually_eq i sort value

/-- The ambient separated reduced product in which all stages are realized. -/
def ambient : Structure.{u, v, w, max x κ} L :=
  C.toDirectedEmbeddingSystem.ambient

/-- Representatives which agree on an eventual tail define the same point in
the separated reduced product. -/
theorem separation_mk_eq_of_eventuallyEq (sort : L.SortType)
    {left right : ReducedProduct.Representative C.tailUltrafilter
      (fun i ↦ (C.model i).toPrestructure) sort}
    (h : ∀ᶠ i in C.tailUltrafilter, left i = right i) :
    (SeparationQuotient.mk left : (C.ambient).Carrier sort) =
      SeparationQuotient.mk right :=
  C.toDirectedEmbeddingSystem.separation_mk_eq_of_eventuallyEq sort h

/-- Stage representatives preserve the metric exactly after separation. -/
theorem nndist_stageRepresentative (i : ι) (sort : L.SortType)
    (left right : (C.model i).Carrier sort) :
    nndist (C.stageRepresentative i sort left)
        (C.stageRepresentative i sort right) = nndist left right :=
  C.toDirectedEmbeddingSystem.nndist_stageRepresentative i sort left right

theorem stageRepresentative_function_eventually {arity : ℕ}
    {domain : Context L arity} {codomain : L.SortType}
    (i : ι) (symbol : L.Function domain codomain)
    (arguments : (C.model i).toPrestructure.Assignment domain) :
    ∀ᶠ j in C.tailUltrafilter,
      C.stageRepresentative i codomain
          ((C.model i).functionInterpretation symbol arguments) j =
        ReducedProduct.functionInterpretation C.tailUltrafilter
          (fun k ↦ (C.model k).toPrestructure) symbol
          (fun a ↦ C.stageRepresentative i (domain a) (arguments a)) j :=
  C.toDirectedEmbeddingSystem.stageRepresentative_function_eventually i symbol arguments

theorem stageRepresentative_predicate_eventually {arity : ℕ}
    {domain : Context L arity} (i : ι) (symbol : L.Predicate domain)
    (arguments : (C.model i).toPrestructure.Assignment domain) :
    ∀ᶠ j in C.tailUltrafilter,
      (C.model j).predicateInterpretation symbol
          (ReducedProduct.coordinateAssignment C.tailUltrafilter
            (fun k ↦ (C.model k).toPrestructure)
            (fun a ↦ C.stageRepresentative i (domain a) (arguments a)) j) =
        (C.model i).predicateInterpretation symbol arguments :=
  C.toDirectedEmbeddingSystem.stageRepresentative_predicate_eventually i symbol arguments

/-- The canonical exact embedding of a stage into the separated reduced
product realization. -/
def stageEmbedding (i : ι) :
    Embedding (C.model i).toPrestructure C.ambient.toPrestructure :=
  C.toDirectedEmbeddingSystem.stageEmbedding i

theorem formula_stageRepresentative_eventually {arity : ℕ}
    {domain : Context L arity} (i : ι) (formula : Formula L domain)
    (assignment : (C.model i).toPrestructure.Assignment domain) :
    ∀ᶠ j in C.tailUltrafilter,
      formula.realize (C.model j).toPrestructure
          (ReducedProduct.coordinateAssignment C.tailUltrafilter
            (fun k ↦ (C.model k).toPrestructure)
            (fun a ↦ C.stageRepresentative i (domain a) (assignment a)) j) =
        formula.realize (C.model i).toPrestructure assignment := by
  classical
  filter_upwards [(eventually_ge_atTop i).filter_mono C.tailUltrafilter_le_atTop] with j hij
  calc
    _ = formula.realize (C.model j).toPrestructure
        ((C.map hij).toEmbedding.mapAssignment assignment) := by
      apply congrArg (formula.realize (C.model j).toPrestructure)
      funext a
      simp [ReducedProduct.coordinateAssignment, stageRepresentative,
        DirectedEmbeddingSystem.stageRepresentative, toDirectedEmbeddingSystem, hij,
        Embedding.mapAssignment]
    _ = _ := ((C.map hij).map_formula formula assignment).symm

/-- Every stage maps elementarily into the ambient reduced-product
realization. -/
def stageElementaryEmbedding (i : ι) :
    ElementaryEmbedding (C.model i).toPrestructure C.ambient.toPrestructure where
  toEmbedding := C.stageEmbedding i
  map_formula := by
    intro arity domain formula assignment
    let rawAssignment : (ReducedProduct.rawPrestructure C.tailUltrafilter
        (fun j ↦ (C.model j).toPrestructure)).Assignment domain :=
      fun a ↦ C.stageRepresentative i (domain a) (assignment a)
    symm
    change formula.realize (ReducedProduct.reducedProduct C.tailUltrafilter
          (fun j ↦ (C.model j).toPrestructure)).toPrestructure
        ((ReducedProduct.rawPrestructure C.tailUltrafilter
          (fun j ↦ (C.model j).toPrestructure)).separationEmbedding.mapAssignment
            rawAssignment) =
      formula.realize (C.model i).toPrestructure assignment
    rw [ReducedProduct.formula_realize_reduced]
    calc
      _ = TruthValue.ultralimit C.tailUltrafilter (fun _ ↦
          formula.realize (C.model i).toPrestructure assignment) := by
        apply Ultralimit.congr
        exact C.formula_stageRepresentative_eventually i formula assignment
      _ = _ := Ultralimit.const C.tailUltrafilter _

theorem stageRepresentative_map_eventually {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    ∀ᶠ k in C.tailUltrafilter,
      C.stageRepresentative j sort (C.map hij sort value) k =
        C.stageRepresentative i sort value k :=
  C.toDirectedEmbeddingSystem.stageRepresentative_map_eventually hij sort value

/-- The stage embeddings commute with the transition maps. -/
theorem stageEmbedding_map {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    C.stageEmbedding j sort (C.map hij sort value) =
      C.stageEmbedding i sort value :=
  C.toDirectedEmbeddingSystem.stageEmbedding_map hij sort value

/-- The sortwise union of the stage images in the ambient reduced product. -/
def stageCarrier (sort : L.SortType) : Set (C.ambient.Carrier sort) :=
  C.toDirectedEmbeddingSystem.stageCarrier sort

/-- The union of the coherent stage images is a substructure of the ambient
reduced product. -/
def unionSubstructure : Substructure C.ambient.toPrestructure :=
  C.toDirectedEmbeddingSystem.unionSubstructure

/-- Every finite assignment from the union is already contained in one stage
image. -/
theorem exists_stage_assignment {arity : ℕ} {domain : Context L arity}
    (assignment : C.unionSubstructure.toPrestructure.Assignment domain) :
    ∃ (k : ι) (source : (C.model k).toPrestructure.Assignment domain),
      C.unionSubstructure.inclusion.mapAssignment assignment =
        (C.stageEmbedding k).mapAssignment source :=
  C.toDirectedEmbeddingSystem.exists_stage_assignment assignment

/-- The union inclusion has the approximate quantifier witnesses required by
Tarski--Vaught. -/
theorem union_hasApproximateQuantifierWitnesses :
    C.unionSubstructure.inclusion.HasApproximateQuantifierWitnesses := by
  intro arity domain sort body assignment ε hε
  obtain ⟨k, source, hsource⟩ := C.exists_stage_assignment assignment
  obtain ⟨hinf, hsup⟩ :=
    (C.stageElementaryEmbedding k).hasApproximateQuantifierWitnesses
      body source ε hε
  constructor
  · obtain ⟨value, hvalue⟩ := hinf
    refine ⟨⟨C.stageEmbedding k sort value, ⟨k, value, rfl⟩⟩, ?_⟩
    have hcons :
        (Fin.cons (C.stageEmbedding k sort value)
          (C.unionSubstructure.inclusion.mapAssignment assignment) :
            C.ambient.toPrestructure.Assignment (Context.cons sort domain)) =
        Fin.cons (C.stageEmbedding k sort value)
          ((C.stageEmbedding k).mapAssignment source) :=
      congrArg (fun tail ↦ (Fin.cons (C.stageEmbedding k sort value) tail :
        C.ambient.toPrestructure.Assignment (Context.cons sort domain))) hsource
    simp only [Substructure.inclusion_apply]
    rw [hcons, hsource]
    simpa only [stageElementaryEmbedding] using hvalue
  · obtain ⟨value, hvalue⟩ := hsup
    refine ⟨⟨C.stageEmbedding k sort value, ⟨k, value, rfl⟩⟩, ?_⟩
    have hcons :
        (Fin.cons (C.stageEmbedding k sort value)
          (C.unionSubstructure.inclusion.mapAssignment assignment) :
            C.ambient.toPrestructure.Assignment (Context.cons sort domain)) =
        Fin.cons (C.stageEmbedding k sort value)
          ((C.stageEmbedding k).mapAssignment source) :=
      congrArg (fun tail ↦ (Fin.cons (C.stageEmbedding k sort value) tail :
        C.ambient.toPrestructure.Assignment (Context.cons sort domain))) hsource
    simp only [Substructure.inclusion_apply]
    rw [hcons, hsource]
    simpa only [stageElementaryEmbedding] using hvalue

/-- Tarski--Vaught for the union of an elementary directed system. -/
theorem union_isElementary : C.unionSubstructure.IsElementary :=
  C.unionSubstructure.inclusion.isElementary_of_approximateQuantifierWitnesses
    C.union_hasApproximateQuantifierWitnesses

/-- The elementary inclusion of the directed union into its ambient reduced
product. -/
def unionElementaryEmbedding :
    ElementaryEmbedding C.unionSubstructure.toPrestructure C.ambient.toPrestructure :=
  C.unionSubstructure.elementaryEmbedding C.union_isElementary

/-- A stage embedding with codomain restricted to the union. -/
def stageEmbeddingToUnion (i : ι) :
    Embedding (C.model i).toPrestructure C.unionSubstructure.toPrestructure :=
  C.toDirectedEmbeddingSystem.stageEmbeddingToUnion i

/-- The restricted stage embeddings retain the transition compatibility. -/
theorem stageEmbeddingToUnion_map {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    C.stageEmbeddingToUnion j sort (C.map hij sort value) =
      C.stageEmbeddingToUnion i sort value :=
  C.toDirectedEmbeddingSystem.stageEmbeddingToUnion_map hij sort value

/-- Every stage embeds elementarily into the directed union. -/
def stageElementaryEmbeddingToUnion (i : ι) :
    ElementaryEmbedding (C.model i).toPrestructure
      C.unionSubstructure.toPrestructure where
  toEmbedding := C.stageEmbeddingToUnion i
  map_formula := by
    intro arity domain formula assignment
    calc
      _ = formula.realize C.ambient.toPrestructure
          ((C.stageEmbedding i).mapAssignment assignment) :=
        (C.stageElementaryEmbedding i).map_formula formula assignment
      _ = formula.realize C.unionSubstructure.toPrestructure
          ((C.stageEmbeddingToUnion i).mapAssignment assignment) := by
        symm
        exact C.unionElementaryEmbedding.map_formula formula
          ((C.stageEmbeddingToUnion i).mapAssignment assignment)

/-- The completed directed union.  The intervening union can be incomplete,
as in BBHU's countable-cofinality examples. -/
def completedUnion : Structure L :=
  C.toDirectedEmbeddingSystem.completedUnion

instance completedUnion_completeSpace (sort : L.SortType) :
    CompleteSpace (C.completedUnion.Carrier sort) :=
  C.toDirectedEmbeddingSystem.completedUnion_completeSpace sort

/-- The directed union embeds densely and elementarily in its completion. -/
def unionCompletionElementaryEmbedding :
    ElementaryEmbedding C.unionSubstructure.toPrestructure
      C.completedUnion.toPrestructure :=
  C.unionSubstructure.toPrestructure.completionElementaryEmbedding

/-- The directed union is sortwise dense in its completed union. -/
theorem denseRange_unionCompletionElementaryEmbedding (sort : L.SortType) :
    DenseRange (C.unionCompletionElementaryEmbedding sort) :=
  C.unionSubstructure.toPrestructure.denseRange_toCompletedCarrier sort

/-- Continuous Tarski's union theorem: every stage of an elementary directed
system embeds elementarily into the completed union. -/
def stageElementaryEmbeddingToCompletedUnion (i : ι) :
    ElementaryEmbedding (C.model i).toPrestructure
      C.completedUnion.toPrestructure :=
  C.unionCompletionElementaryEmbedding.comp
    (C.stageElementaryEmbeddingToUnion i)

/-- The elementary stage embeddings into the completed union commute with
the system transition maps. -/
theorem stageElementaryEmbeddingToCompletedUnion_map {i j : ι} (hij : i ≤ j)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    C.stageElementaryEmbeddingToCompletedUnion j sort (C.map hij sort value) =
      C.stageElementaryEmbeddingToCompletedUnion i sort value := by
  change C.unionCompletionElementaryEmbedding sort
      (C.stageEmbeddingToUnion j sort (C.map hij sort value)) =
    C.unionCompletionElementaryEmbedding sort
      (C.stageEmbeddingToUnion i sort value)
  rw [C.stageEmbeddingToUnion_map hij sort value]

end ElementaryDirectedSystem

end

end ContinuousLogic
