import ContinuousLogic.Elementary.DirectedColimits
import ContinuousLogic.Elementary.Universe
import ContinuousLogic.Elementary.Enlargement
import ContinuousLogic.Elementary.FiniteParameterWitness
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Saturated elementary extensions from regular enlargement chains

This file proves BBHU Proposition 7.10 for regular cardinals.  Starting from
an arbitrary structure, Mathlib's transfinite successor iterator repeatedly
applies the explicit ultrapower enlargement from `Elementary.Enlargement` and
uses raw elementary directed unions at limit stages.  Regularity places every
small parameter family in one stage, and the next enlargement realizes the
reciprocal approximations of each finitely satisfiable type.

No compactness theorem or saturated-extension existence theorem is assumed:
the complete tower and its saturation proof are constructed here.
-/

namespace ContinuousLogic

noncomputable section

open Cardinal CategoryTheory
open CategoryTheory.SmallObject

universe u v w x

/-- A family of fewer than `c` stages in the initial ordinal of a regular
cardinal `c` has a common upper stage. -/
theorem exists_upperBound_toType_of_isRegular
    {c : Cardinal.{u}} (hc : c.IsRegular)
    {ι : Type u} (hι : #ι < c) (stage : ι → c.ord.ToType) :
    ∃ bound : c.ord.ToType, ∀ i, stage i ≤ bound := by
  let stageOrdinal : ι → Ordinal.{u} := fun i ↦ (stage i : Ordinal)
  have hsup : iSup stageOrdinal < c.ord :=
    iSup_lt_ord_of_isRegular hc hι fun i ↦ Ordinal.typein_lt_self (stage i)
  let bound : c.ord.ToType := Ordinal.ToType.mk ⟨iSup stageOrdinal, hsup⟩
  refine ⟨bound, ?_⟩
  intro i
  rw [← (Ordinal.ToType.mk).apply_symm_apply (stage i)]
  apply (Ordinal.ToType.mk).monotone
  exact Ordinal.le_iSup stageOrdinal i

/-- An elementary chain in which every stage has a later enlargement.  All
stage carriers live in one universe, as required for a Lean family. -/
structure RegularEnlargementChain (L : Signature.{u, v, w})
    (cardinal : Cardinal.{max u v w x}) where
  regular : cardinal.IsRegular
  system : ElementaryDirectedSystem.{u, v, w, max u v w x,
    max u v w x} L cardinal.ord.ToType
  laterEnlargement : ∀ i, ∃ j, ∃ hij : i ≤ j,
    (system.map hij).IsEnlargement

namespace RegularEnlargementChain

variable {L : Signature.{u, v, w}} {cardinal : Cardinal.{max u v w x}}
  (C : RegularEnlargementChain.{u, v, w, x} L cardinal)

@[reducible] def indexNonempty : Nonempty cardinal.ord.ToType :=
  Ordinal.nonempty_toType_iff.mpr C.regular.ord_pos.ne'

/-- The raw elementary union of the chain, kept uncompleted so every element
is represented at an actual stage. -/
def unionStructure : Structure.{u, v, w, max u v w x} L := by
  letI : Nonempty cardinal.ord.ToType := C.indexNonempty
  exact C.system.unionSubstructure.toStructure

/-- A small family of points in the raw union is represented in one common
stage. -/
theorem exists_stage_parameters
    [Nonempty cardinal.ord.ToType]
    {Parameters : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameters sort → (unionStructure C).Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < cardinal) :
    ∃ (stage : cardinal.ord.ToType)
      (source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort),
      ∀ sort name,
        C.system.stageEmbeddingToUnion stage sort (source sort name) =
          parameter sort name := by
  let TotalParameter := Σ sort, Parameters sort
  let parameterStage : TotalParameter → cardinal.ord.ToType := fun name ↦
    Classical.choose (parameter name.1 name.2).property
  let parameterSource (name : TotalParameter) :
      (C.system.model (parameterStage name)).Carrier name.1 :=
    Classical.choose (Classical.choose_spec
      (parameter name.1 name.2).property)
  have hparameterSource (name : TotalParameter) :
      C.system.stageEmbedding (parameterStage name) name.1
          (parameterSource name) = (parameter name.1 name.2).1 :=
    Classical.choose_spec (Classical.choose_spec
      (parameter name.1 name.2).property)
  obtain ⟨stage, hstage⟩ := exists_upperBound_toType_of_isRegular
    C.regular hcard parameterStage
  let source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort :=
    fun sort name ↦ C.system.map (hstage ⟨sort, name⟩) sort
      (parameterSource ⟨sort, name⟩)
  refine ⟨stage, source, ?_⟩
  intro sort name
  apply Subtype.ext
  exact (C.system.stageEmbedding_map (hstage ⟨sort, name⟩) sort
    (parameterSource ⟨sort, name⟩)).trans
      (hparameterSource ⟨sort, name⟩)

/-- A finite family of conditions exactly realized in the raw union over a
small parameter family has a simultaneous approximate witness in one stage.
-/
theorem exists_stage_forall_violation_lt
    [Nonempty cardinal.ord.ToType]
    {Parameters : L.SortType → Type (max u v w x)}
    {arity conditionCount : ℕ} {domain : Context L arity}
    (parameter : ∀ sort, Parameters sort → (unionStructure C).Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < cardinal)
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    (ambientTuple : (unionStructure C).Assignment domain)
    (hsatisfied : ∀ i,
      (conditions i).SatisfiedBy (unionStructure C).toPrestructure
        parameter ambientTuple)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (stage : cardinal.ord.ToType)
      (source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort)
      (tuple : (C.system.model stage).Assignment domain),
      (∀ sort name,
        C.system.stageEmbeddingToUnion stage sort (source sort name) =
          parameter sort name) ∧
      ∀ i,
        ((conditions i).condition.violationFormula.realize
          (C.system.model stage).toPrestructure
          ((conditions i).assignment (C.system.model stage).toPrestructure
            source tuple) : ℝ) < ε := by
  obtain ⟨stage, source, hsource⟩ :=
    C.exists_stage_parameters parameter hcard
  let fallback : ∀ sort, (C.system.model stage).Carrier sort :=
    fun sort ↦ Classical.choice
      (inferInstance : Nonempty ((C.system.model stage).Carrier sort))
  have hparameter :
      (fun sort name ↦
        C.system.stageElementaryEmbeddingToUnion stage sort
          (source sort name)) = parameter := by
    funext sort name
    exact hsource sort name
  have hambient : ∀ i, (conditions i).SatisfiedBy
      (unionStructure C).toPrestructure
      (fun sort name ↦
        C.system.stageElementaryEmbeddingToUnion stage sort
          (source sort name)) ambientTuple := by
    rw [hparameter]
    exact hsatisfied
  obtain ⟨tuple, htuple⟩ :=
    ParameterizedFormulaCondition.exists_forall_violation_lt_of_elementaryEmbedding
      conditions (C.system.stageElementaryEmbeddingToUnion stage)
      source fallback ambientTuple hambient ε hε
  exact ⟨stage, source, tuple, hsource, htuple⟩

/-- The source-element names used by the enlargement beginning at one stage.
-/
abbrev StageNames (stage : cardinal.ord.ToType) (sort : L.SortType) :=
  ElementaryEmbedding.LiftedSourceNames.{u, v, w, max u v w x,
    max u v w x} (C.system.model stage).toPrestructure sort

/-- Regard each parameter represented in a stage as one of that stage's
canonical enlargement names. -/
def stageParameterName
    {Parameters : L.SortType → Type (max u v w x)}
    {stage : cardinal.ord.ToType}
    (source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort) :
    ∀ sort, Parameters sort → StageNames C stage sort :=
  fun _ name ↦ ULift.up (source _ name)

/-- Reindex one union condition by its representing stage elements and then
take one reciprocal violation approximation. -/
def stageApproximation
    {Parameters : L.SortType → Type (max u v w x)}
    {arity : ℕ} {domain : Context L arity}
    {stage : cardinal.ord.ToType}
    (source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort)
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (level : ℕ) :
    ParameterizedFormulaCondition L (StageNames C stage) domain :=
  (condition.reindexParameters (stageParameterName C source))
    |>.reciprocalApproximation level

/-- All reciprocal violation approximations of a partial type, with its
parameters renamed by their representatives in one stage. -/
def stageApproximationType
    {Parameters : L.SortType → Type (max u v w x)}
    {arity : ℕ} {domain : Context L arity}
    {stage : cardinal.ord.ToType}
    (source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort)
    (partialType : TuplePartialType L Parameters domain) :
    TuplePartialType L (StageNames C stage) domain :=
  { approximation | ∃ condition ∈ partialType, ∃ level,
      approximation = stageApproximation C source condition level }

/-- The stage approximation type is finitely satisfiable in its stage. -/
theorem stageApproximationType_finitelySatisfiable
    [Nonempty cardinal.ord.ToType]
    {Parameters : L.SortType → Type (max u v w x)}
    {arity : ℕ} {domain : Context L arity}
    (parameter : ∀ sort, Parameters sort → (unionStructure C).Carrier sort)
    {stage : cardinal.ord.ToType}
    (source : ∀ sort, Parameters sort → (C.system.model stage).Carrier sort)
    (hsource : ∀ sort name,
      C.system.stageEmbeddingToUnion stage sort (source sort name) =
        parameter sort name)
    (partialType : TuplePartialType L Parameters domain)
    (hfinite : partialType.FinitelySatisfiableIn
      (unionStructure C).toPrestructure parameter) :
    (stageApproximationType C source partialType).FinitelySatisfiableIn
      (C.system.model stage).toPrestructure
      (ElementaryEmbedding.liftedSourceParameter
        (M := (C.system.model stage).toPrestructure)) := by
  classical
  intro fragment hfragment
  let IndexedCondition := { condition // condition ∈ fragment }
  let enumeration : Fin (Fintype.card IndexedCondition) ≃ IndexedCondition :=
    (Fintype.equivFin IndexedCondition).symm
  have hrepresentation (i : Fin (Fintype.card IndexedCondition)) :
      ∃ condition ∈ partialType, ∃ level,
        (enumeration i).1 = stageApproximation C source condition level :=
    hfragment (enumeration i).1 (enumeration i).2
  let condition (i : Fin (Fintype.card IndexedCondition)) :
      ParameterizedFormulaCondition L Parameters domain :=
    Classical.choose (hrepresentation i)
  have hcondition (i : Fin (Fintype.card IndexedCondition)) :
      condition i ∈ partialType :=
    (Classical.choose_spec (hrepresentation i)).1
  let level (i : Fin (Fintype.card IndexedCondition)) : ℕ :=
    Classical.choose (Classical.choose_spec (hrepresentation i)).2
  have henumeration (i : Fin (Fintype.card IndexedCondition)) :
      (enumeration i).1 = stageApproximation C source (condition i) (level i) :=
    Classical.choose_spec (Classical.choose_spec (hrepresentation i)).2
  let originalFragment :
      Finset (ParameterizedFormulaCondition L Parameters domain) :=
    Finset.univ.image condition
  have horiginalFragment : ∀ original ∈ originalFragment,
      original ∈ partialType := by
    intro original horiginal
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp horiginal
    exact hcondition i
  obtain ⟨ambientTuple, hambientTuple⟩ :=
    hfinite originalFragment horiginalFragment
  have hambient : ∀ i, (condition i).SatisfiedBy
      (unionStructure C).toPrestructure
      (fun sort name ↦ C.system.stageElementaryEmbeddingToUnion stage sort
        (source sort name)) ambientTuple := by
    intro i
    have hsatisfied := hambientTuple (condition i) (by
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ i, rfl⟩)
    have hparameter :
        (fun sort name ↦ C.system.stageElementaryEmbeddingToUnion stage sort
          (source sort name)) = parameter := by
      funext sort name
      exact hsource sort name
    rw [hparameter]
    exact hsatisfied
  let fallback : ∀ sort, (C.system.model stage).Carrier sort :=
    fun sort ↦ Classical.choice
      (inferInstance : Nonempty ((C.system.model stage).Carrier sort))
  obtain ⟨tuple, htuple⟩ :=
    ParameterizedFormulaCondition.exists_forall_reciprocalApproximation_satisfiedBy_of_elementaryEmbedding
      condition (C.system.stageElementaryEmbeddingToUnion stage)
      source fallback ambientTuple hambient level
  refine ⟨tuple, ?_⟩
  intro approximation hmem
  let index : Fin (Fintype.card IndexedCondition) :=
    enumeration.symm ⟨approximation, hmem⟩
  have hindexed : enumeration index = ⟨approximation, hmem⟩ :=
    enumeration.apply_symm_apply ⟨approximation, hmem⟩
  have happroximation : approximation =
      stageApproximation C source (condition index) (level index) := by
    have hvalue : (enumeration index).1 = approximation :=
      congrArg Subtype.val hindexed
    exact hvalue.symm.trans (henumeration index)
  rw [happroximation]
  rw [stageApproximation,
    ParameterizedFormulaCondition.reciprocalApproximation_reindexParameters]
  rw [ParameterizedFormulaCondition.satisfiedBy_reindexParameters]
  exact htuple index

/-- The raw union of a regular enlargement chain is saturated over every
parameter family of total cardinal below the chain cardinal. -/
theorem unionStructure_isSaturated :
    IsSaturated (unionStructure C).toPrestructure cardinal := by
  letI : Nonempty cardinal.ord.ToType := C.indexNonempty
  intro Parameters parameter hcard arity domain partialType hfinite
  obtain ⟨stage, source, hsource⟩ :=
    C.exists_stage_parameters parameter hcard
  obtain ⟨later, hlater, henlargement⟩ := C.laterEnlargement stage
  have happroxFinite := C.stageApproximationType_finitelySatisfiable
    parameter source hsource partialType hfinite
  obtain ⟨laterTuple, hrealized⟩ :=
    henlargement arity domain (stageApproximationType C source partialType)
      happroxFinite
  let unionTuple : (unionStructure C).Assignment domain :=
    (C.system.stageEmbeddingToUnion later).mapAssignment laterTuple
  refine ⟨unionTuple, ?_⟩
  intro condition hcondition
  apply condition.satisfiedBy_of_forall_reciprocalApproximation
  intro level
  have hmember : stageApproximation C source condition level ∈
      stageApproximationType C source partialType :=
    ⟨condition, hcondition, level, rfl⟩
  have hlaterSatisfies :=
    hrealized (stageApproximation C source condition level) hmember
  rw [stageApproximation,
    ParameterizedFormulaCondition.reciprocalApproximation_reindexParameters,
    ParameterizedFormulaCondition.satisfiedBy_reindexParameters]
      at hlaterSatisfies
  have hunionSatisfies :=
    ((condition.reciprocalApproximation level)
      |>.satisfiedBy_iff_elementaryEmbedding
        (C.system.stageElementaryEmbeddingToUnion later)
        (fun sort name ↦ C.system.map hlater sort (source sort name))
        laterTuple).mp hlaterSatisfies
  have hparameterLater :
      (fun sort name ↦ C.system.stageElementaryEmbeddingToUnion later sort
        (C.system.map hlater sort (source sort name))) = parameter := by
    funext sort name
    exact (C.system.stageEmbeddingToUnion_map hlater sort
      (source sort name)).trans (hsource sort name)
  rw [hparameterLater] at hunionSatisfies
  exact hunionSatisfies

end RegularEnlargementChain

namespace RegularEnlargementConstruction

variable {L : Signature.{u, v, w}}

/-- Successor operation given by the explicit ultrapower enlargement from
BBHU Lemma 7.9.  The chosen carrier universe is closed under this
construction. -/
def succStruct
    (initial : Structure.{u, v, w, max u v w x} L) :
    SuccStruct (ElementaryStructure.{u, v, w, max u v w x} L) where
  X₀ := initial
  succ M :=
    (ultrapowerEnlargement.{u, v, w, max u v w x,
      max u v w x} M).target
  toSucc M :=
    (ultrapowerEnlargement.{u, v, w, max u v w x,
      max u v w x} M).embedding

/-- The coherent transfinite diagram generated by repeated ultrapower
enlargements and raw elementary unions. -/
noncomputable def iterationFunctor
    (J : Type (max u v w x)) [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J]
    (initial : Structure.{u, v, w, max u v w x} L) :
    Functor J (ElementaryStructure.{u, v, w, max u v w x} L) := by
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) J
  exact (succStruct initial).iterationFunctor J

/-- Every immediate transition in the transfinite diagram is an enlargement.
-/
theorem iterationFunctor_map_succ_isEnlargement
    {J : Type (max u v w x)} [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J]
    (initial : Structure.{u, v, w, max u v w x} L)
    (j : J) (hj : ¬ IsMax j) :
    ((iterationFunctor J initial).map
      (homOfLE (Order.le_succ j))).IsEnlargement := by
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) J
  change (((succStruct initial).iterationFunctor J).map
      (homOfLE (Order.le_succ j))).IsEnlargement
  rw [(succStruct initial).iterationFunctor_map_succ j hj]
  exact (ultrapowerEnlargement
    (((succStruct initial).iterationFunctor J).obj j)).isEnlargement.comp
      ((succStruct initial).iterationFunctorObjSuccIso j hj).inv

/-- The canonical regular enlargement chain starting from `M`. -/
noncomputable def regularChain (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) : RegularEnlargementChain L cardinal := by
  letI : Nonempty cardinal.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr regular.ord_pos.ne'
  letI : OrderBot cardinal.ord.ToType :=
    Ordinal.toTypeOrderBot regular.ord_pos.ne'
  letI : NoMaxOrder cardinal.ord.ToType :=
    Cardinal.noMaxOrder regular.aleph0_le
  let initial : Structure.{u, v, w, max u v w x} L :=
    Structure.universeLift.{u, v, w, x, max u v w} M
  let diagram := iterationFunctor cardinal.ord.ToType initial
  let system := ElementaryStructure.directedSystemOfFunctor diagram
  refine
    { regular := regular
      system := system
      laterEnlargement := ?_ }
  intro i
  exact ⟨Order.succ i, Order.le_succ i,
    iterationFunctor_map_succ_isEnlargement initial i (not_isMax i)⟩

end RegularEnlargementConstruction

/-- A structure together with an elementary embedding into a saturated
target. -/
structure SaturatedElementaryExtension
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x}) where
  target : Structure.{u, v, w, max u v w x} L
  embedding : ElementaryEmbedding M.toPrestructure target.toPrestructure
  isSaturated : IsSaturated target.toPrestructure cardinal

/-- BBHU Proposition 7.10 for regular cardinals: every structure has a
regular-cardinal-saturated elementary extension. -/
noncomputable def regularSaturatedElementaryExtension
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) :
    SaturatedElementaryExtension M cardinal := by
  letI : Nonempty cardinal.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr regular.ord_pos.ne'
  letI : OrderBot cardinal.ord.ToType :=
    Ordinal.toTypeOrderBot regular.ord_pos.ne'
  letI : NoMaxOrder cardinal.ord.ToType :=
    Cardinal.noMaxOrder regular.aleph0_le
  let initial : Structure.{u, v, w, max u v w x} L :=
    Structure.universeLift.{u, v, w, x, max u v w} M
  let diagram := RegularEnlargementConstruction.iterationFunctor
    cardinal.ord.ToType initial
  let system := ElementaryStructure.directedSystemOfFunctor diagram
  let chain : RegularEnlargementChain L cardinal :=
    { regular := regular
      system := system
      laterEnlargement := fun i ↦
        ⟨Order.succ i, Order.le_succ i,
          RegularEnlargementConstruction.iterationFunctor_map_succ_isEnlargement
            initial i (not_isMax i)⟩ }
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) cardinal.ord.ToType
  let initialToBottom : ElementaryEmbedding initial.toPrestructure
      (diagram.obj ⊥).toPrestructure := by
    change ElementaryEmbedding initial.toPrestructure
      (((RegularEnlargementConstruction.succStruct initial).iterationFunctor
        cardinal.ord.ToType).obj ⊥).toPrestructure
    exact ((RegularEnlargementConstruction.succStruct initial)
      |>.iterationFunctorObjBotIso cardinal.ord.ToType).inv
  exact
    { target := chain.unionStructure
      embedding :=
        (chain.system.stageElementaryEmbeddingToUnion ⊥).comp
          (initialToBottom.comp
            M.toPrestructure.universeLiftElementaryEmbedding)
      isSaturated := chain.unionStructure_isSaturated }

/-- BBHU Proposition 7.10: every structure has a `kappa`-saturated elementary
extension for every infinite cardinal `kappa`.  The tower is constructed at
the regular successor cardinal and saturation is restricted back to `kappa`.
-/
noncomputable def saturatedElementaryExtension
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (hinfinite : ℵ₀ ≤ cardinal) :
    SaturatedElementaryExtension M cardinal := by
  let extension := regularSaturatedElementaryExtension M (Order.succ cardinal)
    (Cardinal.isRegular_succ hinfinite)
  exact
    { target := extension.target
      embedding := extension.embedding
      isSaturated := extension.isSaturated.mono (Order.le_succ cardinal) }

end

end ContinuousLogic
