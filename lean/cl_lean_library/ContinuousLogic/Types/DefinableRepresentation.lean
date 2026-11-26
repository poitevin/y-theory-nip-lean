import ContinuousLogic.Types.DefinablePredicates
import ContinuousLogic.Types.DenseParameters

/-!
# Structure predicates as type-space predicates

This module proves the representation and elementary-extension results of
BBHU 9.8--9.9.  A fixed sequence of increasingly accurate formula
approximations is uniformly Cauchy on the complete type space, and its limit
recovers the original structure predicate on realized types.  Elementary
embeddings induce inclusions of type spaces, so density of realized source
types proves uniqueness of the extension.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped Topology

universe u v w x y z

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- The error used for the canonical approximation sequence. -/
private def approximationError (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private theorem approximationError_pos (n : ℕ) :
    0 < approximationError n := by
  unfold approximationError
  positivity

private theorem approximationError_tendsto_zero :
    Tendsto approximationError atTop (nhds 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- A deterministic choice of a formula within `1 / (n + 1)` of a
structure definable predicate. -/
private noncomputable def approximationFormula
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) : ParameterizedFormula L Parameters domain :=
  Classical.choose
    (predicate.exists_formula_uniformly_close (approximationError_pos n))

private theorem approximationFormula_close
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) (tuple : M.Assignment domain) :
    dist ((approximationFormula predicate n).value M parameter tuple)
      (predicate tuple) < approximationError n :=
  Classical.choose_spec
    (predicate.exists_formula_uniformly_close (approximationError_pos n)) tuple

/-- Formula evaluations associated to the canonical approximation sequence.
-/
private noncomputable def approximationEvaluation
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) : C(CompleteTypeSpace M parameter domain, TruthValue) :=
  CompleteTypeSpace.formulaEvaluation (approximationFormula predicate n)

private theorem dist_approximationEvaluation_le
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (first second : ℕ) :
    dist (approximationEvaluation predicate first)
        (approximationEvaluation predicate second) ≤
      approximationError first + approximationError second := by
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro type
  apply CompleteTypeSpace.evaluation_dist_le_of_realized
  intro tuple
  calc
    dist ((approximationFormula predicate first).value M parameter tuple)
        ((approximationFormula predicate second).value M parameter tuple) ≤
      dist ((approximationFormula predicate first).value M parameter tuple)
          (predicate tuple) +
        dist (predicate tuple)
          ((approximationFormula predicate second).value M parameter tuple) :=
      dist_triangle _ _ _
    _ ≤ approximationError first + approximationError second := by
      gcongr
      · exact (approximationFormula_close predicate first tuple).le
      · simpa only [dist_comm] using
          (approximationFormula_close predicate second tuple).le

private theorem cauchySeq_approximationEvaluation
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    CauchySeq (approximationEvaluation predicate) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have heventually : ∀ᶠ n : ℕ in atTop,
      approximationError n < ε / 2 :=
    (tendsto_order.1 approximationError_tendsto_zero).2 (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 heventually
  refine ⟨N, fun first hfirst second hsecond ↦ ?_⟩
  exact (dist_approximationEvaluation_le predicate first second).trans_lt
    (by linarith [hN first hfirst, hN second hsecond])

/-- The continuous predicate on complete types canonically associated to a
structure definable predicate. -/
noncomputable def toContinuousMap
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    C(CompleteTypeSpace M parameter domain, TruthValue) :=
  limUnder atTop (approximationEvaluation predicate)

private theorem approximationEvaluation_tendsto
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    Tendsto (approximationEvaluation predicate) atTop
      (nhds predicate.toContinuousMap) :=
  (cauchySeq_approximationEvaluation predicate).tendsto_limUnder

private theorem dist_approximationEvaluation_toContinuousMap_le
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (n : ℕ) :
    dist (approximationEvaluation predicate n) predicate.toContinuousMap ≤
      approximationError n := by
  apply le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.dist (approximationEvaluation_tendsto predicate))
    (by
      simpa using
        (tendsto_const_nhds.add approximationError_tendsto_zero))
  intro m
  exact dist_approximationEvaluation_le predicate n m

/-- The type-space representation recovers the predicate on every tuple of
the original structure. -/
@[simp]
theorem toContinuousMap_realizedType
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    predicate.toContinuousMap (CompleteTypeSpace.realizedType M parameter tuple) =
      predicate tuple := by
  let point := CompleteTypeSpace.realizedType M parameter tuple
  have hrepresentation : Tendsto
      (fun n ↦ approximationEvaluation predicate n point) atTop
      (nhds (predicate.toContinuousMap point)) :=
    (continuous_eval_const point).tendsto predicate.toContinuousMap |>.comp
      (approximationEvaluation_tendsto predicate)
  have hpredicate : Tendsto
      (fun n ↦ approximationEvaluation predicate n point) atTop
      (nhds (predicate tuple)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have heventually : ∀ᶠ n : ℕ in atTop,
        approximationError n < ε :=
      (tendsto_order.1 approximationError_tendsto_zero).2 ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 heventually
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa only [point, approximationEvaluation,
      CompleteTypeSpace.formulaEvaluation_apply,
      CompleteTypeSpace.realizedType_apply] using
        (approximationFormula_close predicate n tuple).trans (hN n hn)
  exact tendsto_nhds_unique hrepresentation hpredicate

/-- A structure definable predicate, represented intrinsically on the
complete type space. -/
noncomputable def toTypeSpace
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    CompleteTypeSpace.DefinablePredicate
      (domain := domain) (M := M) (parameter := parameter) :=
  CompleteTypeSpace.definablePredicateOfContinuous predicate.toContinuousMap

@[simp]
theorem toTypeSpace_realizedType
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    predicate.toTypeSpace (CompleteTypeSpace.realizedType M parameter tuple) =
      predicate tuple :=
  predicate.toContinuousMap_realizedType tuple

end StructureDefinablePredicate

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- A tuple mapped through an elementary embedding represents the same type
over the source parameters as the original tuple. -/
theorem typeOfElementaryExtension_mapAssignment
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : M.Assignment domain) :
    typeOfElementaryExtension (parameter := parameter)
        embedding (embedding.toEmbedding.mapAssignment tuple) =
      realizedType M parameter tuple := by
  simpa [ElementaryEmbedding.comp, ElementaryEmbedding.id,
    typeOfElementaryExtension, realizedType, Embedding.comp, Embedding.id,
    Embedding.mapAssignment] using
    (typeOfElementaryExtension_comp_mapAssignment
      (parameter := parameter) (ElementaryEmbedding.id M) embedding tuple)

/-- Inclusion of complete types along an elementary embedding.  Both spaces
live in the same profile space; elementarity says every source-realized
profile is also target-realized. -/
def elementaryEmbeddingMap
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    CompleteTypeSpace M parameter domain →
      CompleteTypeSpace N
        (fun sort name ↦ embedding sort (parameter sort name)) domain :=
  fun type ↦ ⟨type.1, by
    have hsubset :
        Set.range (realizedCompleteTypeProfile (domain := domain) M parameter) ⊆
          Set.range (realizedCompleteTypeProfile (domain := domain) N
            (fun sort name ↦ embedding sort (parameter sort name))) := by
      rintro _ ⟨tuple, rfl⟩
      refine ⟨embedding.toEmbedding.mapAssignment tuple, ?_⟩
      exact congrArg Subtype.val
        (typeOfElementaryExtension_mapAssignment
          (parameter := parameter) embedding tuple)
    exact closure_mono hsubset type.2⟩

theorem continuous_elementaryEmbeddingMap
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    Continuous (elementaryEmbeddingMap
      (domain := domain) (parameter := parameter) embedding) :=
  continuous_subtype_val.subtype_mk _

theorem elementaryEmbeddingMap_injective
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    Function.Injective (elementaryEmbeddingMap
      (domain := domain) (parameter := parameter) embedding) := by
  intro first second hequal
  apply Subtype.ext
  have hvalue := congrArg Subtype.val hequal
  change first.1 = second.1
  change first.1 = second.1 at hvalue
  exact hvalue

/-- Elementary extensions do not add complete types over the named source
parameters: every target-realized profile already lies in the source closure.
-/
theorem elementaryEmbeddingMap_surjective
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    Function.Surjective (elementaryEmbeddingMap
      (domain := domain) (parameter := parameter) embedding) := by
  intro target
  have hsource : target.1 ∈ CompleteTypeSpace M parameter domain := by
    apply closure_minimal _ isClosed_closure target.2
    rintro _ ⟨tuple, rfl⟩
    exact realizedProfile_mem_completeTypeSpace
      (parameter := parameter) embedding tuple
  refine ⟨⟨target.1, hsource⟩, ?_⟩
  apply Subtype.ext
  rfl

theorem elementaryEmbeddingMap_isHomeomorph
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    IsHomeomorph (elementaryEmbeddingMap
      (domain := domain) (parameter := parameter) embedding) := by
  rw [isHomeomorph_iff_continuous_bijective]
  exact ⟨continuous_elementaryEmbeddingMap embedding,
    elementaryEmbeddingMap_injective embedding,
    elementaryEmbeddingMap_surjective embedding⟩

/-- The logic-topology homeomorphism on complete type spaces induced by an
elementary embedding. -/
noncomputable def elementaryEmbeddingHomeomorph
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    CompleteTypeSpace M parameter domain ≃ₜ
      CompleteTypeSpace N
        (fun sort name ↦ embedding sort (parameter sort name)) domain :=
  (elementaryEmbeddingMap_isHomeomorph
    (domain := domain) (parameter := parameter) embedding).homeomorph
      (elementaryEmbeddingMap
        (domain := domain) (parameter := parameter) embedding)

@[simp]
theorem elementaryEmbeddingHomeomorph_apply
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (type : CompleteTypeSpace M parameter domain) :
    elementaryEmbeddingHomeomorph
        (domain := domain) (parameter := parameter) embedding type =
      elementaryEmbeddingMap
        (domain := domain) (parameter := parameter) embedding type :=
  rfl

@[simp]
theorem elementaryEmbeddingMap_realizedType
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : M.Assignment domain) :
    elementaryEmbeddingMap (domain := domain) (parameter := parameter)
        embedding (realizedType M parameter tuple) =
      realizedType N
        (fun sort name ↦ embedding sort (parameter sort name))
        (embedding.toEmbedding.mapAssignment tuple) := by
  apply Subtype.ext
  exact (congrArg Subtype.val
    (typeOfElementaryExtension_mapAssignment
      (parameter := parameter) embedding tuple)).symm

@[simp]
theorem elementaryEmbeddingMap_typeOfElementaryExtension
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (tuple : N.Assignment domain) :
    elementaryEmbeddingMap (domain := domain) (parameter := parameter)
        embedding (typeOfElementaryExtension
          (parameter := parameter) embedding tuple) =
      realizedType N
        (fun sort name ↦ embedding sort (parameter sort name)) tuple := by
  apply Subtype.ext
  rfl

/-- Restrict a type-space definable predicate to realized tuples in its base
structure. -/
def DefinablePredicate.toStructure
    (predicate : DefinablePredicate
      (domain := domain) (M := M) (parameter := parameter)) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦ predicate (realizedType M parameter tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      exists_coordinate_uniformly_close_of_mem_closure
        (evaluation := formulaEvaluation (M := M) (parameter := parameter))
        predicate.toContinuousMap predicate.mem_closure hε
    refine ⟨formula, fun tuple ↦ ?_⟩
    simpa only [formulaEvaluation_apply, realizedType_apply, Real.dist_eq]
      using hformula (realizedType M parameter tuple)

@[simp]
theorem DefinablePredicate.toStructure_apply
    (predicate : DefinablePredicate
      (domain := domain) (M := M) (parameter := parameter))
    (tuple : M.Assignment domain) :
    predicate.toStructure tuple = predicate (realizedType M parameter tuple) :=
  rfl

end CompleteTypeSpace

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Restricting the type-space representation to the base structure returns
the original predicate. -/
@[simp]
theorem toTypeSpace_toStructure
    (predicate : StructureDefinablePredicate L Parameters domain M parameter) :
    predicate.toTypeSpace.toStructure = predicate := by
  apply StructureDefinablePredicate.ext
  funext tuple
  exact predicate.toTypeSpace_realizedType tuple

/-- Restrict a definable predicate along an elementary embedding.  The same
formulas approximate the restriction because their values are preserved on
mapped tuples. -/
def restrict
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (predicate : StructureDefinablePredicate L Parameters domain N
      (fun sort name ↦ embedding sort (parameter sort name))) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦
    predicate (embedding.toEmbedding.mapAssignment tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      predicate.exists_formula_uniformly_close hε
    refine ⟨formula, fun tuple ↦ ?_⟩
    have hvalue :
        formula.value N
            (fun sort name ↦ embedding sort (parameter sort name))
            (embedding.toEmbedding.mapAssignment tuple) =
          formula.value M parameter tuple := by
      have htype := congrArg (fun type ↦ type.1 formula)
        (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
          (parameter := parameter) embedding tuple)
      simpa only [CompleteTypeSpace.typeOfElementaryExtension_apply,
        CompleteTypeSpace.realizedType_apply] using htype
    rw [← hvalue]
    exact hformula (embedding.toEmbedding.mapAssignment tuple)

@[simp]
theorem restrict_apply
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (predicate : StructureDefinablePredicate L Parameters domain N
      (fun sort name ↦ embedding sort (parameter sort name)))
    (tuple : M.Assignment domain) :
    predicate.restrict embedding tuple =
      predicate (embedding.toEmbedding.mapAssignment tuple) :=
  rfl

/-- The canonical extension of a definable predicate along an elementary
embedding, obtained by evaluating its type-space representation on the type
of the ambient tuple over the source. -/
noncomputable def extend
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    StructureDefinablePredicate L Parameters domain N
      (fun sort name ↦ embedding sort (parameter sort name)) where
  toFun := fun tuple ↦ predicate.toContinuousMap
    (CompleteTypeSpace.typeOfElementaryExtension
      (parameter := parameter) embedding tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      CompleteTypeSpace.exists_formula_uniformly_close
        predicate.toContinuousMap hε
    refine ⟨formula, fun tuple ↦ ?_⟩
    simpa only [CompleteTypeSpace.formulaEvaluation_apply,
      CompleteTypeSpace.typeOfElementaryExtension_apply, Real.dist_eq]
      using hformula (CompleteTypeSpace.typeOfElementaryExtension
        (parameter := parameter) embedding tuple)

@[simp]
theorem extend_apply
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) (tuple : N.Assignment domain) :
    predicate.extend embedding tuple = predicate.toContinuousMap
      (CompleteTypeSpace.typeOfElementaryExtension
        (parameter := parameter) embedding tuple) :=
  rfl

/-- The canonical extension agrees with the original predicate on the
embedded source structure. -/
@[simp]
theorem extend_mapAssignment
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) (tuple : M.Assignment domain) :
    predicate.extend embedding (embedding.toEmbedding.mapAssignment tuple) =
      predicate tuple := by
  rw [extend_apply,
    CompleteTypeSpace.typeOfElementaryExtension_mapAssignment]
  exact predicate.toContinuousMap_realizedType tuple

@[simp]
theorem restrict_extend
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    (predicate.extend embedding).restrict embedding = predicate := by
  apply StructureDefinablePredicate.ext
  funext tuple
  exact predicate.extend_mapAssignment embedding tuple

private theorem approximationFormula_extend_close_le
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) (n : ℕ)
    (tuple : N.Assignment domain) :
    dist ((approximationFormula predicate n).value N
        (fun sort name ↦ embedding sort (parameter sort name)) tuple)
      (predicate.extend embedding tuple) ≤ approximationError n := by
  let type := CompleteTypeSpace.typeOfElementaryExtension
    (parameter := parameter) embedding tuple
  calc
    dist ((approximationFormula predicate n).value N
        (fun sort name ↦ embedding sort (parameter sort name)) tuple)
      (predicate.extend embedding tuple) =
        dist (approximationEvaluation predicate n type)
          (predicate.toContinuousMap type) := rfl
    _ ≤ dist (approximationEvaluation predicate n)
        predicate.toContinuousMap :=
      ContinuousMap.dist_apply_le_dist type
    _ ≤ approximationError n :=
      dist_approximationEvaluation_toContinuousMap_le predicate n

private theorem dist_iInf_le_of_forall_dist_le
    {Index : Type*} [Nonempty Index]
    (first second : Index → TruthValue) {bound : ℝ}
    (h : ∀ index, dist (first index) (second index) ≤ bound) :
    dist (⨅ index, first index) (⨅ index, second index) ≤ bound := by
  change |((↑(⨅ index, first index) : ℝ) -
    (↑(⨅ index, second index) : ℝ))| ≤ bound
  apply abs_coe_iInf_sub_coe_iInf_le
  intro index
  simpa only [Real.dist_eq] using h index

private theorem dist_iSup_le_of_forall_dist_le
    {Index : Type*} [Nonempty Index]
    (first second : Index → TruthValue) {bound : ℝ}
    (h : ∀ index, dist (first index) (second index) ≤ bound) :
    dist (⨆ index, first index) (⨆ index, second index) ≤ bound := by
  change |((↑(⨆ index, first index) : ℝ) -
    (↑(⨆ index, second index) : ℝ))| ≤ bound
  apply abs_coe_iSup_sub_coe_iSup_le
  intro index
  simpa only [Real.dist_eq] using h index

/-- Quantifying the canonical extension and then restricting to the embedded
source tuple gives the same infimum as quantifying in the source.  This is the
parameterized form of the infimum half of BBHU Lemma 9.6. -/
theorem iInf_extend_mapAssignment {bound : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) (tuple : M.Assignment domain) :
    (predicate.extend embedding).iInf
        (embedding.toEmbedding.mapAssignment tuple) =
      predicate.iInf tuple := by
  apply dist_eq_zero.mp
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto'
      tendsto_const_nhds
      (by simpa using (approximationError_tendsto_zero.add
        approximationError_tendsto_zero))
    intro n
    let formula := approximationFormula predicate n
    have hformula :
        formula.iInfHead.value N
            (fun sort name ↦ embedding sort (parameter sort name))
            (embedding.toEmbedding.mapAssignment tuple) =
          formula.iInfHead.value M parameter tuple := by
      have htype := congrArg
        (fun type ↦ type.1 formula.iInfHead)
        (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
          (parameter := parameter) embedding tuple)
      simpa only [CompleteTypeSpace.typeOfElementaryExtension_apply,
        CompleteTypeSpace.realizedType_apply] using htype
    calc
      dist ((predicate.extend embedding).iInf
          (embedding.toEmbedding.mapAssignment tuple))
          (predicate.iInf tuple) ≤
        dist ((predicate.extend embedding).iInf
            (embedding.toEmbedding.mapAssignment tuple))
            (formula.iInfHead.value N
              (fun sort name ↦ embedding sort (parameter sort name))
              (embedding.toEmbedding.mapAssignment tuple)) +
          dist (formula.iInfHead.value N
              (fun sort name ↦ embedding sort (parameter sort name))
              (embedding.toEmbedding.mapAssignment tuple))
            (predicate.iInf tuple) := dist_triangle _ _ _
      _ = dist ((predicate.extend embedding).iInf
            (embedding.toEmbedding.mapAssignment tuple))
            (formula.iInfHead.value N
              (fun sort name ↦ embedding sort (parameter sort name))
              (embedding.toEmbedding.mapAssignment tuple)) +
          dist (formula.iInfHead.value M parameter tuple)
            (predicate.iInf tuple) := by rw [hformula]
      _ ≤ approximationError n + approximationError n := by
        apply add_le_add
        · rw [ParameterizedFormula.value_iInfHead]
          apply dist_iInf_le_of_forall_dist_le
          intro value
          simpa only [StructureDefinablePredicate.iInf, dist_comm] using
            approximationFormula_extend_close_le predicate embedding n
              (Fin.cons value
                (embedding.toEmbedding.mapAssignment tuple))
        · rw [ParameterizedFormula.value_iInfHead]
          apply dist_iInf_le_of_forall_dist_le
          intro value
          simpa only [StructureDefinablePredicate.iInf, dist_comm] using
            (approximationFormula_close predicate n
              (Fin.cons value tuple)).le
  · exact dist_nonneg

/-- Supremum analogue of `iInf_extend_mapAssignment`, completing the
parameterized BBHU Lemma 9.6 statement. -/
theorem iSup_extend_mapAssignment {bound : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) (tuple : M.Assignment domain) :
    (predicate.extend embedding).iSup
        (embedding.toEmbedding.mapAssignment tuple) =
      predicate.iSup tuple := by
  apply dist_eq_zero.mp
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto'
      tendsto_const_nhds
      (by simpa using (approximationError_tendsto_zero.add
        approximationError_tendsto_zero))
    intro n
    let formula := approximationFormula predicate n
    have hformula :
        formula.iSupHead.value N
            (fun sort name ↦ embedding sort (parameter sort name))
            (embedding.toEmbedding.mapAssignment tuple) =
          formula.iSupHead.value M parameter tuple := by
      have htype := congrArg
        (fun type ↦ type.1 formula.iSupHead)
        (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
          (parameter := parameter) embedding tuple)
      simpa only [CompleteTypeSpace.typeOfElementaryExtension_apply,
        CompleteTypeSpace.realizedType_apply] using htype
    calc
      dist ((predicate.extend embedding).iSup
          (embedding.toEmbedding.mapAssignment tuple))
          (predicate.iSup tuple) ≤
        dist ((predicate.extend embedding).iSup
            (embedding.toEmbedding.mapAssignment tuple))
            (formula.iSupHead.value N
              (fun sort name ↦ embedding sort (parameter sort name))
              (embedding.toEmbedding.mapAssignment tuple)) +
          dist (formula.iSupHead.value N
              (fun sort name ↦ embedding sort (parameter sort name))
              (embedding.toEmbedding.mapAssignment tuple))
            (predicate.iSup tuple) := dist_triangle _ _ _
      _ = dist ((predicate.extend embedding).iSup
            (embedding.toEmbedding.mapAssignment tuple))
            (formula.iSupHead.value N
              (fun sort name ↦ embedding sort (parameter sort name))
              (embedding.toEmbedding.mapAssignment tuple)) +
          dist (formula.iSupHead.value M parameter tuple)
            (predicate.iSup tuple) := by rw [hformula]
      _ ≤ approximationError n + approximationError n := by
        apply add_le_add
        · rw [ParameterizedFormula.value_iSupHead]
          apply dist_iSup_le_of_forall_dist_le
          intro value
          simpa only [StructureDefinablePredicate.iSup, dist_comm] using
            approximationFormula_extend_close_le predicate embedding n
              (Fin.cons value
                (embedding.toEmbedding.mapAssignment tuple))
        · rw [ParameterizedFormula.value_iSupHead]
          apply dist_iSup_le_of_forall_dist_le
          intro value
          simpa only [StructureDefinablePredicate.iSup, dist_comm] using
            (approximationFormula_close predicate n
              (Fin.cons value tuple)).le
  · exact dist_nonneg

/-- A definable predicate over the embedded source parameters has at most one
extension agreeing with the source predicate.  This is BBHU Proposition 9.8.
-/
theorem extend_unique
    (predicate : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (extension : StructureDefinablePredicate L Parameters domain N
      (fun sort name ↦ embedding sort (parameter sort name)))
    (hagrees : ∀ tuple : M.Assignment domain,
      extension (embedding.toEmbedding.mapAssignment tuple) = predicate tuple) :
    extension = predicate.extend embedding := by
  let inclusion : C(CompleteTypeSpace M parameter domain,
      CompleteTypeSpace N
        (fun sort name ↦ embedding sort (parameter sort name)) domain) :=
    ⟨CompleteTypeSpace.elementaryEmbeddingMap
        (domain := domain) (parameter := parameter) embedding,
      CompleteTypeSpace.continuous_elementaryEmbeddingMap
        (domain := domain) (parameter := parameter) embedding⟩
  let pullback : C(CompleteTypeSpace M parameter domain, TruthValue) :=
    extension.toContinuousMap.comp inclusion
  have hpullback : pullback = predicate.toContinuousMap := by
    apply ContinuousMap.ext
    have hequal : (fun type ↦ pullback type) =
        (fun type ↦ predicate.toContinuousMap type) :=
      (CompleteTypeSpace.denseRange_realizedType
        (domain := domain) M parameter).equalizer
          pullback.continuous predicate.toContinuousMap.continuous (by
            funext tuple
            dsimp only [Function.comp_apply, pullback, inclusion,
              ContinuousMap.comp_apply]
            change extension.toContinuousMap
                (CompleteTypeSpace.elementaryEmbeddingMap
                  (domain := domain) (parameter := parameter) embedding
                  (CompleteTypeSpace.realizedType M parameter tuple)) =
              predicate.toContinuousMap
                (CompleteTypeSpace.realizedType M parameter tuple)
            rw [CompleteTypeSpace.elementaryEmbeddingMap_realizedType,
              extension.toContinuousMap_realizedType,
              predicate.toContinuousMap_realizedType]
            exact hagrees tuple)
    exact congrFun hequal
  apply StructureDefinablePredicate.ext
  funext tuple
  calc
    extension tuple = extension.toContinuousMap
        (CompleteTypeSpace.realizedType N
          (fun sort name ↦ embedding sort (parameter sort name)) tuple) :=
      (extension.toContinuousMap_realizedType tuple).symm
    _ = pullback (CompleteTypeSpace.typeOfElementaryExtension
          (parameter := parameter) embedding tuple) := by
      rw [← CompleteTypeSpace.elementaryEmbeddingMap_typeOfElementaryExtension
        (parameter := parameter) embedding tuple]
      rfl
    _ = predicate.toContinuousMap
        (CompleteTypeSpace.typeOfElementaryExtension
          (parameter := parameter) embedding tuple) :=
      congrArg (fun map ↦ map (CompleteTypeSpace.typeOfElementaryExtension
        (parameter := parameter) embedding tuple)) hpullback
    _ = predicate.extend embedding tuple := rfl

/-- A pointwise uniform distance bound between two definable predicates is
preserved by their canonical extensions along an elementary embedding. -/
theorem dist_extend_le
    (first second : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) {bound : ℝ}
    (hbound : ∀ tuple, dist (first tuple) (second tuple) ≤ bound)
    (tuple : N.Assignment domain) :
    dist (first.extend embedding tuple) (second.extend embedding tuple) ≤
      bound := by
  let good : Set (CompleteTypeSpace M parameter domain) :=
    {type | dist (first.toContinuousMap type) (second.toContinuousMap type) ≤
      bound}
  have hgoodClosed : IsClosed good := by
    exact isClosed_le
      (first.toContinuousMap.continuous.dist second.toContinuousMap.continuous)
      continuous_const
  have hrealized : Set.range
      (CompleteTypeSpace.realizedType M parameter :
        M.Assignment domain → CompleteTypeSpace M parameter domain) ⊆ good := by
    rintro _ ⟨sourceTuple, rfl⟩
    change dist
      (first.toContinuousMap
        (CompleteTypeSpace.realizedType M parameter sourceTuple))
      (second.toContinuousMap
        (CompleteTypeSpace.realizedType M parameter sourceTuple)) ≤ bound
    rw [first.toContinuousMap_realizedType,
      second.toContinuousMap_realizedType]
    exact hbound sourceTuple
  let type := CompleteTypeSpace.typeOfElementaryExtension
    (parameter := parameter) embedding tuple
  have htypeClosure : type ∈ closure (Set.range
      (CompleteTypeSpace.realizedType M parameter :
        M.Assignment domain → CompleteTypeSpace M parameter domain)) := by
    rw [(CompleteTypeSpace.denseRange_realizedType M parameter).closure_range]
    exact Set.mem_univ type
  have htypeGood : type ∈ good :=
    closure_minimal hrealized hgoodClosed htypeClosure
  simpa only [StructureDefinablePredicate.extend_apply, type, good,
    Set.mem_setOf_eq] using htypeGood

/-- A pointwise order relation between two definable predicates is preserved
by their canonical extensions along an elementary embedding. -/
theorem extend_le
    (first second : StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (hle : ∀ tuple, first tuple ≤ second tuple)
    (tuple : N.Assignment domain) :
    first.extend embedding tuple ≤ second.extend embedding tuple := by
  let good : Set (CompleteTypeSpace M parameter domain) :=
    {type | first.toContinuousMap type ≤ second.toContinuousMap type}
  have hgoodClosed : IsClosed good := by
    exact isClosed_le first.toContinuousMap.continuous
      second.toContinuousMap.continuous
  have hrealized : Set.range
      (CompleteTypeSpace.realizedType M parameter :
        M.Assignment domain → CompleteTypeSpace M parameter domain) ⊆ good := by
    rintro _ ⟨sourceTuple, rfl⟩
    change first.toContinuousMap
        (CompleteTypeSpace.realizedType M parameter sourceTuple) ≤
      second.toContinuousMap
        (CompleteTypeSpace.realizedType M parameter sourceTuple)
    rw [first.toContinuousMap_realizedType,
      second.toContinuousMap_realizedType]
    exact hle sourceTuple
  let type := CompleteTypeSpace.typeOfElementaryExtension
    (parameter := parameter) embedding tuple
  have htypeClosure : type ∈ closure (Set.range
      (CompleteTypeSpace.realizedType M parameter :
        M.Assignment domain → CompleteTypeSpace M parameter domain)) := by
    rw [(CompleteTypeSpace.denseRange_realizedType M parameter).closure_range]
    exact Set.mem_univ type
  have htypeGood : type ∈ good :=
    closure_minimal hrealized hgoodClosed htypeClosure
  simpa only [StructureDefinablePredicate.extend_apply, type, good,
    Set.mem_setOf_eq] using htypeGood

/-- Canonical extension commutes with every controlled finitary connective.
Together with the quantifier theorems below, this is the semantic induction
engine behind BBHU Proposition 9.7. -/
theorem extend_applyConnective {count : ℕ} (gate : Connective count)
    (predicates : Fin count →
      StructureDefinablePredicate L Parameters domain M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    (StructureDefinablePredicate.applyConnective gate predicates).extend
        embedding =
      StructureDefinablePredicate.applyConnective gate
        (fun i ↦ (predicates i).extend embedding) := by
  exact (extend_unique
    (StructureDefinablePredicate.applyConnective gate predicates)
    embedding
    (StructureDefinablePredicate.applyConnective gate
      (fun i ↦ (predicates i).extend embedding))
    (fun tuple ↦ by
      simp only [StructureDefinablePredicate.applyConnective,
        extend_mapAssignment])).symm

/-- Canonical extension commutes with infimum quantification. -/
theorem extend_iInf {bound : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    predicate.iInf.extend embedding = (predicate.extend embedding).iInf := by
  exact (extend_unique predicate.iInf embedding
    (predicate.extend embedding).iInf
    (iInf_extend_mapAssignment predicate embedding)).symm

/-- Canonical extension commutes with supremum quantification. -/
theorem extend_iSup {bound : L.SortType}
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) M parameter)
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N) :
    predicate.iSup.extend embedding = (predicate.extend embedding).iSup := by
  exact (extend_unique predicate.iSup embedding
    (predicate.extend embedding).iSup
    (iSup_extend_mapAssignment predicate embedding)).symm

/-- Extension and restriction are inverse for predicates definable over the
embedded source parameters. -/
@[simp]
theorem extend_restrict
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (predicate : StructureDefinablePredicate L Parameters domain N
      (fun sort name ↦ embedding sort (parameter sort name))) :
    (predicate.restrict embedding).extend embedding = predicate := by
  exact (extend_unique (predicate.restrict embedding) embedding predicate
    (fun _ ↦ rfl)).symm

/-- Infima of a predicate definable over source parameters are unchanged by
passing to an elementary extension.  The suffix tuple may itself contain
parameters from the source. -/
theorem iInf_restrict_mapAssignment {bound : L.SortType}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) N
      (fun sort name ↦ embedding sort (parameter sort name)))
    (tuple : M.Assignment domain) :
    predicate.iInf (embedding.toEmbedding.mapAssignment tuple) =
      (predicate.restrict embedding).iInf tuple := by
  have h := iInf_extend_mapAssignment
    (predicate.restrict embedding) embedding tuple
  rw [extend_restrict] at h
  exact h

/-- Supremum half of the elementary-extension invariance in BBHU Lemma 9.6.
-/
theorem iSup_restrict_mapAssignment {bound : L.SortType}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (predicate : StructureDefinablePredicate L Parameters
      (Context.cons bound domain) N
      (fun sort name ↦ embedding sort (parameter sort name)))
    (tuple : M.Assignment domain) :
    predicate.iSup (embedding.toEmbedding.mapAssignment tuple) =
      (predicate.restrict embedding).iSup tuple := by
  have h := iSup_extend_mapAssignment
    (predicate.restrict embedding) embedding tuple
  rw [extend_restrict] at h
  exact h

end StructureDefinablePredicate

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Extending the restriction of a type-space predicate returns the original
predicate.  Thus the structure and type-space presentations are inverse. -/
@[simp]
theorem DefinablePredicate.toStructure_toTypeSpace
    (predicate : DefinablePredicate
      (domain := domain) (M := M) (parameter := parameter)) :
    predicate.toStructure.toTypeSpace = predicate := by
  apply FormulaDefinablePredicate.ext
  apply ContinuousMap.ext
  have hequal :
      (fun type ↦ predicate.toStructure.toTypeSpace.toContinuousMap type) =
        (fun type ↦ predicate.toContinuousMap type) :=
    (denseRange_realizedType (domain := domain) M parameter).equalizer
      predicate.toStructure.toTypeSpace.toContinuousMap.continuous
      predicate.toContinuousMap.continuous (by
        funext tuple
        simp only [Function.comp_apply,
          StructureDefinablePredicate.toTypeSpace_realizedType,
          DefinablePredicate.toStructure_apply])
  exact congrFun hequal

/-- The BBHU 9.9 equivalence between uniform formula closures on one
structure and definable predicates on its complete type space. -/
noncomputable def structureDefinablePredicateEquiv :
    StructureDefinablePredicate L Parameters domain M parameter ≃
      DefinablePredicate (domain := domain) (M := M)
        (parameter := parameter) where
  toFun := StructureDefinablePredicate.toTypeSpace
  invFun := DefinablePredicate.toStructure
  left_inv := StructureDefinablePredicate.toTypeSpace_toStructure
  right_inv := DefinablePredicate.toStructure_toTypeSpace

end CompleteTypeSpace

end

end ContinuousLogic
