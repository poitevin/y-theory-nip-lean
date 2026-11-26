import ContinuousLogic.Elementary.Chains
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration

/-!
# Directed colimits of elementary embeddings

Fixed-universe continuous structures form a category whose morphisms are
elementary embeddings.  Every nonempty directed preorder diagram has a
colimit: the raw elementary union constructed in `Elementary.Chains`.

Keeping the raw union rather than its completion is essential here.  Every
element of the colimit is then represented at an actual stage, while the
Tarski--Vaught theorem already proves that the stage maps and the universal
map are elementary.  These colimits provide the limit stages needed by
Mathlib's transfinite successor iterator.
-/

namespace ContinuousLogic

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x κ

/-- Fixed-universe structures, regarded as objects of the category whose
morphisms are elementary embeddings. -/
abbrev ElementaryStructure (L : Signature.{u, v, w}) :=
  Structure.{u, v, w, x} L

instance (L : Signature.{u, v, w}) :
    Category (ElementaryStructure.{u, v, w, x} L) where
  Hom M N := ElementaryEmbedding M.toPrestructure N.toPrestructure
  id M := ElementaryEmbedding.id M.toPrestructure
  comp f g := g.comp f
  assoc := by
    intro A B C D f g h
    ext sort value
    rfl
  id_comp := by
    intro A B f
    ext sort value
    rfl
  comp_id := by
    intro A B f
    ext sort value
    rfl

namespace ElementaryStructure

/-- A preorder-indexed categorical diagram, regarded as an elementary
directed system. -/
def directedSystemOfFunctor {L : Signature.{u, v, w}}
    {ι : Type κ} [Preorder ι]
    (F : Functor ι (ElementaryStructure.{u, v, w, x} L)) :
    ElementaryDirectedSystem.{u, v, w, x, κ} L ι where
  model i := F.obj i
  map hij := F.map (homOfLE hij)
  map_self i sort value := by
    have h := F.map_id i
    exact congrArg (fun f ↦ f.toEmbedding.toFun sort value) h
  map_map hij hjk sort value := by
    have h := F.map_comp (homOfLE hij) (homOfLE hjk)
    exact congrArg (fun f ↦ f.toEmbedding.toFun sort value) h.symm

variable {L : Signature.{u, v, w}}
  {ι : Type κ} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (F : Functor ι (ElementaryStructure.{u, v, w, max x κ} L))

abbrev system := directedSystemOfFunctor F

/-- The raw elementary union, packaged as a cocone over a categorical
directed diagram. -/
def unionCocone : Cocone F where
  pt := (system F).unionSubstructure.toStructure
  ι :=
    { app := fun i ↦ (system F).stageElementaryEmbeddingToUnion i
      naturality := by
        intro i j f
        apply ElementaryEmbedding.ext
        intro sort value
        exact (system F).stageEmbeddingToUnion_map
          (leOfHom f) sort value }

/-- The underlying function of the universal map out of the raw elementary
union. -/
def unionDescFun (s : Cocone F) (sort : L.SortType) :
    (unionCocone F).pt.Carrier sort → s.pt.Carrier sort :=
  fun value ↦
    let stage := Classical.choose value.property
    let source := Classical.choose (Classical.choose_spec value.property)
    (s.ι.app stage).toEmbedding.toFun sort source

/-- The universal map agrees with every cocone leg, independently of the
representative chosen for a union point. -/
theorem unionDescFun_eq (s : Cocone F) (sort : L.SortType)
    (value : (unionCocone F).pt.Carrier sort) (i : ι)
    (source : (F.obj i).Carrier sort)
    (hsource : (system F).stageEmbedding i sort source = value.1) :
    unionDescFun F s sort value =
      (s.ι.app i).toEmbedding.toFun sort source := by
  let chosenStage := Classical.choose value.property
  let chosenSource := Classical.choose
    (Classical.choose_spec value.property)
  have hchosen : (system F).stageEmbedding chosenStage sort chosenSource =
      value.1 :=
    Classical.choose_spec (Classical.choose_spec value.property)
  obtain ⟨k, hchosenK, hiK⟩ := exists_ge_ge chosenStage i
  have heq : (system F).map hchosenK sort chosenSource =
      (system F).map hiK sort source := by
    apply ((system F).stageEmbedding k).injective sort
    rw [(system F).stageEmbedding_map hchosenK sort chosenSource,
      (system F).stageEmbedding_map hiK sort source, hchosen, hsource]
  have hchosenNat := congrArg
    (fun f ↦ f.toEmbedding.toFun sort chosenSource)
    (s.w (homOfLE hchosenK))
  have hiNat := congrArg (fun f ↦ f.toEmbedding.toFun sort source)
    (s.w (homOfLE hiK))
  change (s.ι.app k).toEmbedding.toFun sort
      ((system F).map hchosenK sort chosenSource) =
    (s.ι.app chosenStage).toEmbedding.toFun sort chosenSource at hchosenNat
  change (s.ι.app k).toEmbedding.toFun sort
      ((system F).map hiK sort source) =
    (s.ι.app i).toEmbedding.toFun sort source at hiNat
  change (s.ι.app chosenStage).toEmbedding.toFun sort chosenSource =
    (s.ι.app i).toEmbedding.toFun sort source
  exact hchosenNat.symm.trans ((congrArg
    ((s.ι.app k).toEmbedding.toFun sort) heq).trans hiNat)

/-- The universal map out of the raw union is a structure embedding. -/
def unionDescEmbedding (s : Cocone F) :
    Embedding (unionCocone F).pt.toPrestructure s.pt.toPrestructure where
  toFun := unionDescFun F s
  isometry := by
    intro sort
    rw [isometry_iff_nndist_eq]
    intro left right
    obtain ⟨leftStage, leftSource, hleft⟩ := left.property
    obtain ⟨rightStage, rightSource, hright⟩ := right.property
    obtain ⟨stage, hleftStage, hrightStage⟩ :=
      exists_ge_ge leftStage rightStage
    let leftAtStage := (system F).map hleftStage sort leftSource
    let rightAtStage := (system F).map hrightStage sort rightSource
    have hleftAtStage :
        (system F).stageEmbedding stage sort leftAtStage = left.1 :=
      ((system F).stageEmbedding_map hleftStage sort leftSource).trans hleft
    have hrightAtStage :
        (system F).stageEmbedding stage sort rightAtStage = right.1 :=
      ((system F).stageEmbedding_map hrightStage sort rightSource).trans hright
    have hleftUnion :
        (system F).stageEmbeddingToUnion stage sort leftAtStage = left := by
      apply Subtype.ext
      exact hleftAtStage
    have hrightUnion :
        (system F).stageEmbeddingToUnion stage sort rightAtStage = right := by
      apply Subtype.ext
      exact hrightAtStage
    rw [unionDescFun_eq F s sort left stage leftAtStage hleftAtStage,
      unionDescFun_eq F s sort right stage rightAtStage hrightAtStage]
    calc
      nndist ((s.ι.app stage).toEmbedding.toFun sort leftAtStage)
          ((s.ι.app stage).toEmbedding.toFun sort rightAtStage) =
          nndist leftAtStage rightAtStage :=
        ((s.ι.app stage).toEmbedding.isometry sort).nndist_eq _ _
      _ = nndist
          ((system F).stageEmbeddingToUnion stage sort leftAtStage)
          ((system F).stageEmbeddingToUnion stage sort rightAtStage) :=
        (((system F).stageEmbeddingToUnion stage).isometry sort
          |>.nndist_eq _ _).symm
      _ = nndist left right := congrArg₂ nndist hleftUnion hrightUnion
  map_function := by
    intro arity domain codomain symbol arguments
    obtain ⟨stage, source, hsource⟩ :=
      (system F).exists_stage_assignment arguments
    have harguments :
        ((system F).stageEmbeddingToUnion stage).mapAssignment source =
          arguments := by
      funext i
      apply Subtype.ext
      exact (congrFun hsource i).symm
    rw [← harguments]
    change unionDescFun F s codomain
        ((system F).unionSubstructure.toPrestructure.functionInterpretation
          symbol (fun i ↦ (system F).stageEmbeddingToUnion stage
            (domain i) (source i))) =
      s.pt.functionInterpretation symbol (fun i ↦
        unionDescFun F s (domain i)
          ((system F).stageEmbeddingToUnion stage (domain i) (source i)))
    rw [← ((system F).stageEmbeddingToUnion stage).map_function symbol source,
      unionDescFun_eq F s codomain _ stage
        ((F.obj stage).functionInterpretation symbol source) rfl,
      (s.ι.app stage).toEmbedding.map_function]
    apply congrArg (s.pt.functionInterpretation symbol)
    funext i
    exact (unionDescFun_eq F s (domain i)
      ((system F).stageEmbeddingToUnion stage (domain i) (source i))
      stage (source i) rfl).symm
  map_predicate := by
    intro arity domain symbol arguments
    obtain ⟨stage, source, hsource⟩ :=
      (system F).exists_stage_assignment arguments
    have harguments :
        ((system F).stageEmbeddingToUnion stage).mapAssignment source =
          arguments := by
      funext i
      apply Subtype.ext
      exact (congrFun hsource i).symm
    rw [← harguments]
    change (system F).unionSubstructure.toPrestructure.predicateInterpretation
        symbol (fun i ↦ (system F).stageEmbeddingToUnion stage
          (domain i) (source i)) =
      s.pt.predicateInterpretation symbol (fun i ↦
        unionDescFun F s (domain i)
          ((system F).stageEmbeddingToUnion stage (domain i) (source i)))
    calc
      _ = (F.obj stage).predicateInterpretation symbol source :=
        ((system F).stageEmbeddingToUnion stage).map_predicate
          symbol source |>.symm
      _ = s.pt.predicateInterpretation symbol (fun i ↦
          (s.ι.app stage).toEmbedding.toFun (domain i) (source i)) :=
        (s.ι.app stage).toEmbedding.map_predicate symbol source
      _ = s.pt.predicateInterpretation symbol (fun i ↦
          unionDescFun F s (domain i)
            ((system F).stageEmbeddingToUnion stage
              (domain i) (source i))) := by
        apply congrArg (s.pt.predicateInterpretation symbol)
        funext i
        exact (unionDescFun_eq F s (domain i)
          ((system F).stageEmbeddingToUnion stage (domain i) (source i))
          stage (source i) rfl).symm

/-- The universal map out of the raw union is elementary. -/
def unionDesc (s : Cocone F) : (unionCocone F).pt ⟶ s.pt where
  toEmbedding := unionDescEmbedding F s
  map_formula := by
    intro arity domain formula assignment
    obtain ⟨stage, source, hsource⟩ :=
      (system F).exists_stage_assignment assignment
    have hassignment :
        ((system F).stageEmbeddingToUnion stage).mapAssignment source =
          assignment := by
      funext i
      apply Subtype.ext
      exact (congrFun hsource i).symm
    rw [← hassignment]
    change formula.realize (system F).unionSubstructure.toPrestructure
        ((system F).stageEmbeddingToUnion stage |>.mapAssignment source) =
      formula.realize s.pt.toPrestructure (fun i ↦
        unionDescFun F s (domain i)
          ((system F).stageEmbeddingToUnion stage (domain i) (source i)))
    calc
      _ = formula.realize (F.obj stage).toPrestructure source :=
        ((system F).stageElementaryEmbeddingToUnion stage).map_formula
          formula source |>.symm
      _ = formula.realize s.pt.toPrestructure (fun i ↦
          (s.ι.app stage).toEmbedding.toFun (domain i) (source i)) :=
        (s.ι.app stage).map_formula formula source
      _ = formula.realize s.pt.toPrestructure (fun i ↦
          unionDescFun F s (domain i)
            ((system F).stageEmbeddingToUnion stage
              (domain i) (source i))) := by
        apply congrArg (formula.realize s.pt.toPrestructure)
        funext i
        exact (unionDescFun_eq F s (domain i)
          ((system F).stageEmbeddingToUnion stage (domain i) (source i))
          stage (source i) rfl).symm

/-- The raw elementary union is the categorical colimit of every nonempty
directed preorder diagram of elementary embeddings. -/
def unionCoconeIsColimit : IsColimit (unionCocone F) where
  desc := unionDesc F
  fac := by
    intro s i
    apply ElementaryEmbedding.ext
    intro sort source
    exact unionDescFun_eq F s sort
      ((system F).stageEmbeddingToUnion i sort source) i source rfl
  uniq := by
    intro s morphism hfactor
    apply ElementaryEmbedding.ext
    intro sort value
    obtain ⟨stage, source, hsource⟩ := value.property
    have hunion :
        (system F).stageEmbeddingToUnion stage sort source = value := by
      apply Subtype.ext
      exact hsource
    have hleg := congrArg
      (fun f ↦ f.toEmbedding.toFun sort source) (hfactor stage)
    change morphism.toEmbedding.toFun sort
        ((system F).stageEmbeddingToUnion stage sort source) =
      (s.ι.app stage).toEmbedding.toFun sort source at hleg
    change morphism.toEmbedding.toFun sort value = unionDescFun F s sort value
    rw [← hunion]
    exact hleg.trans (unionDescFun_eq F s sort
      ((system F).stageEmbeddingToUnion stage sort source)
      stage source rfl).symm

/-- Nonempty directed diagrams have colimits in the elementary-embedding
category, represented by the raw elementary union. -/
instance hasColimit : HasColimit F :=
  HasColimit.mk
    { cocone := unionCocone F
      isColimit := unionCoconeIsColimit F }

/-- A nonempty directed preorder has all colimits of the size needed by the
fixed-universe elementary-embedding category. -/
@[reducible]
def directedHasColimitsOfShape
    (ι : Type κ) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] :
    HasColimitsOfShape ι
      (ElementaryStructure.{u, v, w, max x κ} L) where
  has_colimit diagram := hasColimit diagram

/-- The directed colimits provide exactly the limit-stage hypothesis required
by Mathlib's transfinite successor iterator. -/
@[reducible]
def hasIterationOfShape
    (J : Type κ) [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] :
    HasIterationOfShape J
      (ElementaryStructure.{u, v, w, max x κ} L) where
  hasColimitsOfShape := by
    letI : Nonempty J := ⟨⊥⟩
    exact directedHasColimitsOfShape (L := L) J
  hasColimitsOfShape_of_isSuccLimit j hj := by
    letI : Nonempty (Set.Iio j) := hj.nonempty_Iio.to_subtype
    exact directedHasColimitsOfShape (L := L) (Set.Iio j)

end ElementaryStructure

end

end ContinuousLogic
