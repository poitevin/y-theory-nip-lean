import ContinuousLogic.Elementary.Saturation

/-!
# Existence of enlargements

This file proves BBHU Lemma 7.9.  Simultaneous approximations assign a finite
fragment to every finitely satisfiable finite-tuple partial type over the
source.  A chosen source tuple realizes each such fragment.  The tail
ultrafilter on these approximations and the generic completed reduced-product
construction then realize all of the partial types at once, while the diagonal
map is elementary by Łoś's theorem.

The construction is the reduced-product proof underlying compactness.  It
avoids a second nested constant language and produces a genuine enlargement
without assuming any unformalized model-theoretic result.
-/

namespace ContinuousLogic

noncomputable section

open Filter

universe u v w x y z κ

namespace TupleVariableSource

theorem value_representative_apply
    {L : Signature.{u, v, w}} {ι : Type κ}
    (U : Ultrafilter ι) (M : Prestructure.{u, v, w, x} L)
    {Parameters : L.SortType → Type z}
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
    (source : TupleVariableSource domain Parameters sort)
    (tuples : ι → M.Assignment domain) (index : ι) :
    source.value (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M))
        (fun nameSort name ↦ ReducedProduct.diagonalRaw U M nameSort
          (parameter nameSort name))
        (fun i index ↦ tuples index i) index =
      source.value M parameter (tuples index) := by
  cases source with
  | «variable» var => cases var; rfl
  | parameter name => rfl

end TupleVariableSource

namespace ParameterizedFormulaCondition

theorem satisfiedBy_completedReducedProduct_of_eventually
    {L : Signature.{u, v, w}} {ι : Type κ}
    (U : Ultrafilter ι) (M : Prestructure.{u, v, w, x} L)
    {Parameters : L.SortType → Type z}
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (tuples : ι → M.Assignment domain)
    (heventually : ∀ᶠ index in U,
      condition.SatisfiedBy M parameter (tuples index)) :
    condition.SatisfiedBy
      (ReducedProduct.completedReducedProduct U (fun _ : ι ↦ M)).toPrestructure
      (fun sort name ↦ ReducedProduct.diagonalCompleted U M sort
        (parameter sort name))
      ((ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).completionEmbedding.mapAssignment
        (fun i index ↦ tuples index i)) := by
  let rawParameter : ∀ sort, Parameters sort →
      (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).Carrier sort :=
    fun sort name ↦ ReducedProduct.diagonalRaw U M sort (parameter sort name)
  let rawTuple :
      (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).Assignment domain :=
    fun i index ↦ tuples index i
  let rawAssignment :
      (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).Assignment
        condition.formulaDomain :=
    condition.assignment
      (ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)) rawParameter rawTuple
  have hcoordinate (index : ι) :
      ReducedProduct.coordinateAssignment U (fun _ : ι ↦ M)
          rawAssignment index =
        condition.assignment M parameter (tuples index) := by
    funext i
    exact (condition.source i).value_representative_apply
      U M parameter tuples index
  have hassignment :
      condition.assignment
          (ReducedProduct.completedReducedProduct U
            (fun _ : ι ↦ M)).toPrestructure
          (fun sort name ↦ ReducedProduct.diagonalCompleted U M sort
            (parameter sort name))
          ((ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).completionEmbedding.mapAssignment
            (fun i index ↦ tuples index i)) =
        ((ReducedProduct.rawPrestructure U (fun _ : ι ↦ M)).completionEmbedding.mapAssignment
          rawAssignment) := by
    funext i
    have hmap := (condition.source i).map_value
      (ReducedProduct.rawPrestructure U
        (fun _ : ι ↦ M)).completionElementaryEmbedding rawParameter rawTuple
    simpa [assignment, rawAssignment, rawParameter, rawTuple,
      ReducedProduct.completedReducedProduct, ReducedProduct.diagonalCompleted,
      Prestructure.completionElementaryEmbedding, Embedding.comp,
      Embedding.mapAssignment] using hmap.symm
  cases hcondition : condition.condition with
  | upper formula threshold =>
      simp only [SatisfiedBy, FormulaCondition.SatisfiedBy, hcondition]
      rw [hassignment,
        ReducedProduct.formula_realize_completed U (fun _ : ι ↦ M)
          formula rawAssignment]
      apply TruthValue.ultralimit_coe_le_of_eventually_le
      filter_upwards [heventually] with index hindex
      simpa only [SatisfiedBy, FormulaCondition.SatisfiedBy, hcondition,
        hcoordinate index] using hindex
  | lower formula threshold =>
      simp only [SatisfiedBy, FormulaCondition.SatisfiedBy, hcondition]
      rw [hassignment,
        ReducedProduct.formula_realize_completed U (fun _ : ι ↦ M)
          formula rawAssignment]
      apply TruthValue.le_ultralimit_coe_of_eventually_le
      filter_upwards [heventually] with index hindex
      simpa only [SatisfiedBy, FormulaCondition.SatisfiedBy, hcondition,
        hcoordinate index] using hindex

end ParameterizedFormulaCondition

/-- A finite-tuple partial type over all source elements together with its
finite satisfiability proof. -/
structure FinitelySatisfiableTupleType {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) where
  arity : ℕ
  domain : Context L arity
  partialType : TuplePartialType L
    (ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, y} M) domain
  finitelySatisfiable : partialType.FinitelySatisfiableIn M
    (ElementaryEmbedding.liftedSourceParameter (M := M))

/-- Simultaneous finite approximations to all finitely satisfiable tuple types
over a source. -/
structure EnlargementApproximation {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) where
  fragment :
    (request : FinitelySatisfiableTupleType.{u, v, w, x, y} M) →
      Finset request.partialType

namespace EnlargementApproximation

instance {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L} :
    Nonempty (EnlargementApproximation.{u, v, w, x, y} M) :=
  ⟨⟨fun _ ↦ ∅⟩⟩

instance {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L} :
    LE (EnlargementApproximation.{u, v, w, x, y} M) where
  le left right := ∀ request, left.fragment request ⊆ right.fragment request

instance {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L} :
    PartialOrder (EnlargementApproximation.{u, v, w, x, y} M) where
  le_refl approximation request := Finset.Subset.rfl
  le_trans left middle right hlm hmr request :=
    (hlm request).trans (hmr request)
  le_antisymm left right hlr hrl := by
    cases left with
    | mk left =>
      cases right with
      | mk right =>
        congr
        funext request
        exact Finset.Subset.antisymm (hlr request) (hrl request)

instance {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L} :
    SemilatticeSup (EnlargementApproximation.{u, v, w, x, y} M) where
  sup left right := ⟨fun request ↦ by
    classical
    exact left.fragment request ∪ right.fragment request⟩
  le_sup_left left right request := by
    classical
    exact Finset.subset_union_left
  le_sup_right left right request := by
    classical
    exact Finset.subset_union_right
  sup_le left right upper hlu hru request := by
    classical
    exact Finset.union_subset (hlu request) (hru request)

variable {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)

/-- The tail ultrafilter on simultaneous finite approximations. -/
def ultrafilter :
    Ultrafilter (EnlargementApproximation.{u, v, w, x, y} M) :=
  Ultrafilter.of atTop

/-- A chosen source tuple realizing the requested finite fragment. -/
def tuple
    (approximation : EnlargementApproximation.{u, v, w, x, y} M)
    (request : FinitelySatisfiableTupleType.{u, v, w, x, y} M) :
    M.Assignment request.domain := by
  classical
  let fragment := (approximation.fragment request).image
    (fun condition ↦ condition.1)
  exact Classical.choose (request.finitelySatisfiable fragment (by
    intro condition hcondition
    obtain ⟨namedCondition, _, rfl⟩ := Finset.mem_image.mp hcondition
    exact namedCondition.2))

theorem tuple_satisfies
    (approximation : EnlargementApproximation.{u, v, w, x, y} M)
    (request : FinitelySatisfiableTupleType.{u, v, w, x, y} M)
    (condition : request.partialType)
    (hcondition : condition ∈ approximation.fragment request) :
    condition.1.SatisfiedBy M
      (ElementaryEmbedding.liftedSourceParameter (M := M))
      (tuple M approximation request) := by
  classical
  let fragment := (approximation.fragment request).image
    (fun condition ↦ condition.1)
  exact Classical.choose_spec (request.finitelySatisfiable fragment (by
    intro rawCondition hrawCondition
    obtain ⟨namedCondition, _, rfl⟩ := Finset.mem_image.mp hrawCondition
    exact namedCondition.2)) condition.1
      (Finset.mem_image.mpr ⟨condition, hcondition, rfl⟩)

theorem eventually_condition_mem
    (request : FinitelySatisfiableTupleType.{u, v, w, x, y} M)
    (condition : request.partialType) :
    ∀ᶠ approximation : EnlargementApproximation.{u, v, w, x, y} M in
      ultrafilter M,
      condition ∈ approximation.fragment request := by
  classical
  let lower : EnlargementApproximation.{u, v, w, x, y} M :=
    ⟨Function.update (fun _ ↦ ∅) request {condition}⟩
  have heventually : ∀ᶠ approximation in atTop, lower ≤ approximation :=
    eventually_ge_atTop lower
  filter_upwards [show ∀ᶠ approximation in ultrafilter M,
      lower ≤ approximation from (Ultrafilter.of_le atTop) heventually] with
      approximation happroximation
  exact happroximation request (by simp [lower])

/-- The completed constant reduced product over all simultaneous finite
approximations. -/
def target : Structure.{u, v, w, max u v w x y} L :=
  ReducedProduct.completedReducedProduct (ultrafilter M) (fun _ ↦ M)

/-- The diagonal elementary embedding into the approximation reduced product. -/
def embedding : ElementaryEmbedding M (target M).toPrestructure :=
  ReducedProduct.diagonalCompletedElementaryEmbedding (ultrafilter M) M

/-- The target tuple represented by the chosen finite-fragment witnesses. -/
def realizationTuple
  (request : FinitelySatisfiableTupleType.{u, v, w, x, y} M) :
    (target M).toPrestructure.Assignment request.domain :=
  (ReducedProduct.rawPrestructure (ultrafilter M)
    (fun _ ↦ M)).completionEmbedding.mapAssignment
      (fun i approximation ↦ tuple M approximation request i)

theorem realizationTuple_realizes
    (request : FinitelySatisfiableTupleType.{u, v, w, x, y} M) :
    request.partialType.RealizedBy (target M).toPrestructure
      (fun sort name ↦ embedding M sort name.down)
      (realizationTuple M request) := by
  intro condition hcondition
  let namedCondition : request.partialType := ⟨condition, hcondition⟩
  apply condition.satisfiedBy_completedReducedProduct_of_eventually
    (ultrafilter M) M
    (ElementaryEmbedding.liftedSourceParameter (M := M))
    (fun approximation ↦ tuple M approximation request)
  filter_upwards [eventually_condition_mem M request namedCondition] with
      approximation hmem
  exact tuple_satisfies M approximation request namedCondition hmem

end EnlargementApproximation

/-- Every structure has an enlargement, constructed as a completed constant
reduced product over all simultaneous finite type approximations. -/
def ultrapowerEnlargement {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) : Enlargement M where
  target := EnlargementApproximation.target M.toPrestructure
  embedding := EnlargementApproximation.embedding M.toPrestructure
  isEnlargement := by
    intro arity domain partialType hfinite
    let request : FinitelySatisfiableTupleType M.toPrestructure :=
      { arity := arity
        domain := domain
        partialType := partialType
        finitelySatisfiable := hfinite }
    exact ⟨EnlargementApproximation.realizationTuple M.toPrestructure request,
      EnlargementApproximation.realizationTuple_realizes
        M.toPrestructure request⟩

namespace Enlargement

/-- A countable sequence of conditions finitely satisfiable in the source is
jointly realized in an enlargement.  No saturation of the target is needed. -/
theorem realizes_source_sequence
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (enlargement : Enlargement.{u, v, w, x, y} M)
    {arity : ℕ} {domain : Context L arity}
    (conditions : ℕ → ParameterizedFormulaCondition L
      (ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, y}
        M.toPrestructure) domain)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn conditions
      M.toPrestructure
      (ElementaryEmbedding.liftedSourceParameter (M := M.toPrestructure))) :
    ∃ tuple : enlargement.target.toPrestructure.Assignment domain, ∀ index,
      (conditions index).SatisfiedBy enlargement.target.toPrestructure
        (fun sort name ↦ enlargement.embedding sort name.down) tuple := by
  obtain ⟨tuple, htuple⟩ := enlargement.isEnlargement arity domain
    (Set.range conditions)
    (TuplePartialType.range_finitelySatisfiableIn conditions M.toPrestructure
      (ElementaryEmbedding.liftedSourceParameter (M := M.toPrestructure))
      hfinite)
  exact ⟨tuple, fun index ↦ htuple (conditions index) ⟨index, rfl⟩⟩

/-- Reciprocal approximations finitely satisfiable in the source have one
exact realization in any enlargement. -/
theorem realizes_source_exact_of_reciprocal
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (enlargement : Enlargement.{u, v, w, x, y} M)
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L
      (ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, y}
        M.toPrestructure) domain)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (fun n ↦ formula.upperReciprocal n) M.toPrestructure
      (ElementaryEmbedding.liftedSourceParameter (M := M.toPrestructure))) :
    ∃ tuple : enlargement.target.toPrestructure.Assignment domain,
      formula.exact.SatisfiedBy enlargement.target.toPrestructure
        (fun sort name ↦ enlargement.embedding sort name.down) tuple := by
  obtain ⟨tuple, htuple⟩ := enlargement.realizes_source_sequence
    (fun n ↦ formula.upperReciprocal n) hfinite
  exact ⟨tuple, formula.exact_satisfiedBy_of_forall_upperReciprocal
    enlargement.target.toPrestructure
    (fun sort name ↦ enlargement.embedding sort name.down) tuple htuple⟩

end Enlargement

/-- Unconditional paper-facing form of the enlargement argument: all
reciprocal approximations may be witnessed in the source, while one exact
witness exists in an explicitly constructed elementary extension. -/
theorem exists_elementaryExtension_realizing_source_exact_of_reciprocal
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L
      (ElementaryEmbedding.LiftedSourceNames.{u, v, w, x,
        max u v w x y} M.toPrestructure) domain)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (fun n ↦ formula.upperReciprocal n) M.toPrestructure
      (ElementaryEmbedding.liftedSourceParameter (M := M.toPrestructure))) :
    ∃ (N : Structure.{u, v, w, max u v w x y} L)
      (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
      (tuple : N.toPrestructure.Assignment domain),
      formula.exact.SatisfiedBy N.toPrestructure
        (fun sort name ↦ embedding sort name.down) tuple := by
  let enlargement := ultrapowerEnlargement.{u, v, w, x, y} M
  obtain ⟨tuple, htuple⟩ :=
    enlargement.realizes_source_exact_of_reciprocal formula hfinite
  exact ⟨enlargement.target, enlargement.embedding, tuple, htuple⟩

end

end ContinuousLogic
