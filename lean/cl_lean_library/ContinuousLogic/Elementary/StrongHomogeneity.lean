import ContinuousLogic.Elementary.SaturatedEmbedding

/-!
# Strong homogeneity of small saturated structures

Formula preservation makes the target of a normalized partial elementary map
injective.  Its range and inverse can therefore be reconstructed without a
second stored range or redundant inverse map.  Extension survives inversion,
so saturation supplies both the forth and back successor steps while the
existing chain-union and Zorn machinery supplies a maximal map.  When the
whole many-sorted carrier is below the saturation cardinal, maximality makes
both domain and range total and hence produces an automorphism.

Arbitrarily named parameter maps are normalized to the image of their source
interpretation.  This yields strong homogeneity in the precise reusable form:
two small sortwise parameter interpretations with the same formula values are
carried one to the other by an automorphism.  The total-carrier bound is
explicit; removing it requires BBHU Proposition 7.12's staged construction,
not saturation alone.
-/

namespace ContinuousLogic

noncomputable section

universe u v w y z

open Cardinal

namespace CarrierSubsetPartialMap

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, y} L}
  {N : Structure.{u, v, w, y} L}

/-- Formula-value preservation makes the target interpretation injective on
every sort. -/
theorem target_injective
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (sort : L.SortType) : Function.Injective (p.target sort) := by
  intro left right htarget
  apply ULift.down_injective
  apply Subtype.ext
  apply M.eq_of_nndist_eq_zero
  let domain : Context L 2 := fun _ ↦ sort
  let names : Assignment p.Names domain :=
    fun i ↦ Fin.cases left (fun _ ↦ right) i
  let formula : Formula L domain :=
    .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
  have hvalue := p.sameType formula names
  have hnormalized :
      normalizedDistance M.toPrestructure sort left.down.1 right.down.1 =
        normalizedDistance N.toPrestructure sort
          (p.target sort left) (p.target sort right) := by
    simpa only [formula, names, Formula.realize, Term.realize,
      Context.Variable.lookup, Fin.cases_zero, Fin.cases_succ,
      domain] using hvalue
  have hdistance := (normalizedDistance_eq_iff_nndist_eq
    M.toPrestructure N.toPrestructure sort left.down.1 right.down.1 _ _).mp
      hnormalized
  simpa only [htarget, nndist_self] using hdistance

/-- The normalized target range of a partial map. -/
def range (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    Set (TotalCarrier N.toPrestructure) :=
  { value | ∃ name : p.Names value.1, p.target value.1 name = value.2 }

/-- Choose the unique source name of an element in the normalized target
range. -/
def inverseName
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    ∀ sort,
      ULift.{max u v w y} { value : N.Carrier sort //
        (⟨sort, value⟩ : TotalCarrier N.toPrestructure) ∈ p.range } →
        p.Names sort :=
  fun _ name ↦ Classical.choose name.down.2

theorem target_inverseName
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (sort : L.SortType)
    (name : ULift.{max u v w y} { value : N.Carrier sort //
      (⟨sort, value⟩ : TotalCarrier N.toPrestructure) ∈ p.range }) :
    p.target sort (p.inverseName sort name) = name.down.1 :=
  Classical.choose_spec name.down.2

/-- Reverse a normalized partial map.  Injectivity of the old target makes
the chosen source representative unique. -/
def inverse
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    CarrierSubsetPartialMap N.toPrestructure M.toPrestructure where
  domain := p.range
  target := fun sort name ↦ (p.inverseName sort name).down.1
  sameType := by
    have hsymm : ParameterInterpretationsHaveSameType
        N.toPrestructure M.toPrestructure p.target
          (fun _ name ↦ name.down.1) :=
      by
        intro arity domain formula names
        exact (p.sameType formula names).symm
    have hreindexed : ParameterInterpretationsHaveSameType
        N.toPrestructure M.toPrestructure
          (fun sort name ↦ p.target sort (p.inverseName sort name))
          (fun sort name ↦ (p.inverseName sort name).down.1) := by
      intro arity domain formula names
      exact hsymm formula (fun i ↦ p.inverseName (domain i) (names i))
    intro arity domain formula names
    have hvalue := hreindexed formula names
    have hsource :
        (fun i ↦ p.target (domain i) (p.inverseName (domain i) (names i))) =
          (fun i ↦ (names i).down.1) := by
      funext i
      exact p.target_inverseName (domain i) (names i)
    rw [hsource] at hvalue
    exact hvalue

theorem inverse_target
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (sort : L.SortType) (name : p.Names sort) :
    p.inverse.target sort
        (p.inverse.nameOfMem sort (p.target sort name) ⟨name, rfl⟩) =
      name.down.1 := by
  change (p.inverseName sort
    (p.inverse.nameOfMem sort (p.target sort name) ⟨name, rfl⟩)).down.1 =
      name.down.1
  have hname :
      p.inverseName sort
          (p.inverse.nameOfMem sort (p.target sort name) ⟨name, rfl⟩) =
        name := by
    apply p.target_injective sort
    exact p.target_inverseName sort _
  exact congrArg (fun sourceName : p.Names sort ↦ sourceName.down.1) hname

theorem range_inverse
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    p.inverse.range = p.domain := by
  ext value
  rcases value with ⟨sort, value⟩
  constructor
  · rintro ⟨name, hname⟩
    change (p.inverseName sort name).down.1 = value at hname
    rw [← hname]
    exact (p.inverseName sort name).down.2
  · intro hvalue
    let sourceName := p.nameOfMem sort value hvalue
    let targetName := p.inverse.nameOfMem sort (p.target sort sourceName)
      ⟨sourceName, rfl⟩
    refine ⟨targetName, ?_⟩
    exact p.inverse_target sort sourceName

theorem inverse_inverse_domain
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    p.inverse.inverse.domain = p.domain :=
  p.range_inverse

theorem inverse_inverse_target
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (sort : L.SortType) (name : p.inverse.inverse.Names sort) :
    p.inverse.inverse.target sort name =
      p.target sort
        (p.nameOfMem sort name.down.1
          (by simpa only [inverse_inverse_domain] using name.down.2)) := by
  let inverseRangeName := p.inverse.inverseName sort name
  have hinverseTarget := p.inverse.target_inverseName sort name
  change (p.inverseName sort inverseRangeName).down.1 = name.down.1 at hinverseTarget
  have htarget := p.target_inverseName sort inverseRangeName
  have hsourceName : p.inverseName sort inverseRangeName =
      p.nameOfMem sort name.down.1
        (by simpa only [inverse_inverse_domain] using name.down.2) := by
    apply ULift.down_injective
    apply Subtype.ext
    exact hinverseTarget
  change inverseRangeName.down.1 = _
  rw [← htarget, hsourceName]

/-- Extension is preserved when a partial map is reversed. -/
theorem Extends.inverse
    {p q : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure}
    (hpq : p.Extends q) : p.inverse.Extends q.inverse := by
  rcases hpq with ⟨hdom, htarget⟩
  let hrange : p.range ⊆ q.range := by
    rintro ⟨sort, value⟩ ⟨name, hname⟩
    refine ⟨mapName hdom sort name, ?_⟩
    exact (htarget sort name).trans hname
  refine ⟨hrange, ?_⟩
  intro sort name
  change (q.inverseName sort
      (mapName (p := p.inverse) (q := q.inverse) hrange sort name)).down.1 =
    (p.inverseName sort name).down.1
  have hqTarget :
      q.target sort (q.inverseName sort
        (mapName (p := p.inverse) (q := q.inverse) hrange sort name)) =
        name.down.1 := by
    exact q.target_inverseName sort
      (mapName (p := p.inverse) (q := q.inverse) hrange sort name)
  have hpTarget :
      q.target sort (mapName hdom sort (p.inverseName sort name)) =
        name.down.1 := by
    rw [htarget]
    exact p.target_inverseName sort name
  have hnames :
      q.inverseName sort
          (mapName (p := p.inverse) (q := q.inverse) hrange sort name) =
        mapName hdom sort (p.inverseName sort name) :=
    q.target_injective sort (hqTarget.trans hpTarget.symm)
  exact congrArg (fun sourceName : q.Names sort ↦ sourceName.down.1) hnames

/-- Every partial map extends to its choice-constructed double inverse. -/
theorem extends_inverse_inverse
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    p.Extends p.inverse.inverse := by
  let hdom : p.domain ⊆ p.inverse.inverse.domain := by
    rw [p.inverse_inverse_domain]
  refine ⟨hdom, ?_⟩
  intro sort name
  have htarget := p.inverse_inverse_target sort (mapName hdom sort name)
  simpa only [mapName, nameOfMem] using htarget

/-- Saturation can adjoin a fresh point to the target range by applying the
ordinary successor theorem to the reversed partial map. -/
theorem exists_insert_range_one
    {kappa : Cardinal.{max u v w y}}
    (p : CarrierSubsetPartialMap M.toPrestructure M.toPrestructure)
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hcarrier :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa)
    (sort : L.SortType) (value : M.Carrier sort) :
    (⟨sort, value⟩ : TotalCarrier M.toPrestructure) ∉ p.range →
    ∃ extension : CarrierSubsetPartialMap M.toPrestructure M.toPrestructure,
      p.Extends extension ∧
        (⟨sort, value⟩ : TotalCarrier M.toPrestructure) ∈ extension.range := by
  intro hfresh
  obtain ⟨reverseExtension, hdomain, hextends⟩ :=
    p.inverse.exists_insert_one hsaturated hcarrier sort value hfresh
  refine ⟨reverseExtension.inverse, ?_, ?_⟩
  · exact p.extends_inverse_inverse.trans hextends.inverse
  · rw [range_inverse, hdomain]
    exact Set.mem_insert _ _

/-- Every normalized partial map has an extension maximal among the maps
that extend it. -/
theorem exists_maximal_extension
    (initial : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :
    ∃ maximal, initial.Extends maximal ∧
      ∀ extension, maximal.Extends extension → extension.Extends maximal := by
  let Extension := { p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure //
    initial.Extends p }
  let relation : Extension → Extension → Prop :=
    fun p q ↦ p.1.Extends q.1
  let _ : Nonempty Extension := ⟨⟨initial, Extends.refl initial⟩⟩
  have hzorn : ∃ maximal : Extension,
      ∀ extension, relation maximal extension → relation extension maximal := by
    apply exists_maximal_of_nonempty_chains_bounded
    · intro c hc hne
      let values : Set
          (CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :=
        Subtype.val '' c
      have hvaluesNonempty : values.Nonempty := hne.image Subtype.val
      have hvaluesChain : IsChain Extends values := by
        rintro _ ⟨left, hleft, rfl⟩ _ ⟨right, hright, rfl⟩ hneValues
        have hneSubtype : left ≠ right := by
          intro heq
          apply hneValues
          exact congrArg Subtype.val heq
        exact hc hleft hright hneSubtype
      let upper := chainUnion values hvaluesChain hvaluesNonempty
      have hinitialUpper : initial.Extends upper := by
        obtain ⟨stage, hstage⟩ := hne
        exact stage.2.trans (extends_chainUnion hvaluesChain hvaluesNonempty
          ⟨stage, hstage, rfl⟩)
      refine ⟨⟨upper, hinitialUpper⟩, ?_⟩
      intro stage hstage
      exact extends_chainUnion hvaluesChain hvaluesNonempty
        ⟨stage, hstage, rfl⟩
    · intro a b c hab hbc
      exact hab.trans hbc
  obtain ⟨maximal, hmaximal⟩ := hzorn
  refine ⟨maximal.1, maximal.2, ?_⟩
  intro extension hextends
  exact hmaximal ⟨extension, maximal.2.trans hextends⟩ hextends

/-- A total-domain, total-range normalized map is an isomorphism. -/
def isomorphism_of_domain_range_eq_univ
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (hdomain : p.domain = Set.univ) (hrange : p.range = Set.univ) :
    Isomorphism M.toPrestructure N.toPrestructure where
  toEmbedding :=
    (elementaryEmbedding_of_domain_eq_univ M N p hdomain).toEmbedding
  bijective := by
    intro sort
    constructor
    · exact (elementaryEmbedding_of_domain_eq_univ M N p hdomain).toEmbedding.injective sort
    · intro value
      have hvalue : (⟨sort, value⟩ : TotalCarrier N.toPrestructure) ∈ p.range := by
        rw [hrange]
        trivial
      obtain ⟨name, hname⟩ := hvalue
      refine ⟨name.down.1, ?_⟩
      change p.target sort
        (ULift.up ⟨name.down.1, name.down.2⟩) = value
      have hproof :
          (ULift.up ⟨name.down.1, name.down.2⟩ : p.Names sort) =
            name := by
        apply ULift.down_injective
        apply Subtype.ext
        rfl
      rw [hproof]
      exact hname

/-- A small saturated structure admits a full automorphism extending every
normalized partial elementary self-map. -/
theorem exists_automorphism_extending
    {kappa : Cardinal.{max u v w y}}
    (initial : CarrierSubsetPartialMap M.toPrestructure M.toPrestructure)
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hcarrier :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa) :
    ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
      ∀ sort value
        (hvalue : (⟨sort, value⟩ : TotalCarrier M.toPrestructure) ∈
          initial.domain),
        automorphism sort value =
          initial.target sort (initial.nameOfMem sort value hvalue) := by
  obtain ⟨maximal, hinitial, hmaximal⟩ := initial.exists_maximal_extension
  have hdomain : maximal.domain = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨sort, value⟩
    by_contra hmem
    obtain ⟨extension, hextends⟩ :=
      maximal.exists_insert_one hsaturated hcarrier sort value hmem
    exact hmem (hmaximal extension hextends.2 |>.domain_subset
      (by rw [hextends.1]; exact Set.mem_insert _ _))
  have hrange : maximal.range = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨sort, value⟩
    by_contra hmem
    obtain ⟨extension, hextends, hvalue⟩ :=
      maximal.exists_insert_range_one hsaturated hcarrier sort value hmem
    have hreverse : extension.Extends maximal := hmaximal extension hextends
    exact hmem (hreverse.inverse.domain_subset hvalue)
  let automorphism := isomorphism_of_domain_range_eq_univ maximal hdomain hrange
  refine ⟨automorphism, ?_⟩
  intro sort value hvalue
  change maximal.target sort
      (ULift.up ⟨value, by rw [hdomain]; trivial⟩) =
    initial.target sort (initial.nameOfMem sort value hvalue)
  exact target_nameOfMem_eq_of_extends hinitial sort value hvalue
    (by rw [hdomain]; trivial)

end CarrierSubsetPartialMap

namespace ParameterInterpretationsHaveSameType

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, y} L}
  {N : Structure.{u, v, w, y} L}
  {Parameters : L.SortType → Type z}

/-- Same-type parameter interpretations preserve the sortwise equality
pattern of their names. -/
theorem value_eq_iff
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure source target)
    (sort : L.SortType) (left right : Parameters sort) :
    source sort left = source sort right ↔
      target sort left = target sort right := by
  let domain : Context L 2 := fun _ ↦ sort
  let names : Assignment Parameters domain :=
    fun i ↦ Fin.cases left (fun _ ↦ right) i
  let formula : Formula L domain :=
    .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
  have hvalue := hsame formula names
  have hnormalized :
      normalizedDistance M.toPrestructure sort
          (source sort left) (source sort right) =
        normalizedDistance N.toPrestructure sort
          (target sort left) (target sort right) := by
    simpa only [formula, names, Formula.realize, Term.realize,
      Context.Variable.lookup, Fin.cases_zero, Fin.cases_succ,
      domain] using hvalue
  have hdistance := (normalizedDistance_eq_iff_nndist_eq
    M.toPrestructure N.toPrestructure sort
      (source sort left) (source sort right)
      (target sort left) (target sort right)).mp hnormalized
  constructor
  · intro hsource
    apply N.eq_of_nndist_eq_zero
    rw [← hdistance, hsource, nndist_self]
  · intro htarget
    apply M.eq_of_nndist_eq_zero
    rw [hdistance, htarget, nndist_self]

end ParameterInterpretationsHaveSameType

namespace CarrierSubsetPartialMap

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, y} L}
  {N : Structure.{u, v, w, y} L}
  {Parameters : L.SortType → Type z}

/-- Normalize an arbitrarily named same-type parameter map to the literal
image of its source interpretation. -/
def ofParameterSameType
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure source target) :
    CarrierSubsetPartialMap M.toPrestructure N.toPrestructure where
  domain := { value | ∃ name : Parameters value.1,
    source value.1 name = value.2 }
  target := fun sort name ↦
    target sort (Classical.choose name.down.2)
  sameType := by
    intro arity domain formula names
    let chosen : Assignment Parameters domain :=
      fun i ↦ Classical.choose (names i).down.2
    have hvalue := hsame formula chosen
    have hsource :
        (fun i ↦ source (domain i) (chosen i)) =
          (fun i ↦ (names i).down.1) := by
      funext i
      exact Classical.choose_spec (names i).down.2
    rw [hsource] at hvalue
    exact hvalue

theorem ofParameterSameType_source_mem
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure source target)
    (sort : L.SortType) (name : Parameters sort) :
    (⟨sort, source sort name⟩ : TotalCarrier M.toPrestructure) ∈
      (ofParameterSameType source target hsame).domain :=
  ⟨name, rfl⟩

theorem ofParameterSameType_target
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure source target)
    (sort : L.SortType) (name : Parameters sort) :
    (ofParameterSameType source target hsame).target sort
        ((ofParameterSameType source target hsame).nameOfMem sort
          (source sort name)
          (ofParameterSameType_source_mem source target hsame sort name)) =
      target sort name := by
  change target sort (Classical.choose
    (ofParameterSameType_source_mem source target hsame sort name)) =
      target sort name
  apply (hsame.value_eq_iff sort _ _).mp
  exact Classical.choose_spec
    (ofParameterSameType_source_mem source target hsame sort name)

/-- A saturated target extends every normalized partial map whose whole
source is below the saturation cardinal to a total elementary embedding. -/
theorem exists_elementaryEmbedding_extending
    {kappa : Cardinal.{max u v w y}}
    (initial : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (hsaturated : IsSaturated N.toPrestructure kappa)
    (hsource :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa) :
    ∃ embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure,
      ∀ sort value
        (hvalue : (⟨sort, value⟩ : TotalCarrier M.toPrestructure) ∈
          initial.domain),
        embedding sort value =
          initial.target sort (initial.nameOfMem sort value hvalue) := by
  obtain ⟨maximal, hinitial, hmaximal⟩ := initial.exists_maximal_extension
  have hdomain : maximal.domain = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨sort, value⟩
    by_contra hmem
    obtain ⟨extension, hextends⟩ :=
      maximal.exists_insert_one hsaturated hsource sort value hmem
    exact hmem (hmaximal extension hextends.2 |>.domain_subset
      (by rw [hextends.1]; exact Set.mem_insert _ _))
  let embedding := elementaryEmbedding_of_domain_eq_univ M N maximal hdomain
  refine ⟨embedding, ?_⟩
  intro sort value hvalue
  change maximal.target sort
      (ULift.up ⟨value, by rw [hdomain]; trivial⟩) =
    initial.target sort (initial.nameOfMem sort value hvalue)
  exact target_nameOfMem_eq_of_extends hinitial sort value hvalue
    (by rw [hdomain]; trivial)

/-- BBHU Proposition 7.12's relative successor fact: a saturated target
contains an elementary copy of a small source extending any prescribed
same-type parameter correspondence. -/
theorem exists_elementaryEmbedding_of_parameterSameType
    {kappa : Cardinal.{max u v w y}}
    (hsaturated : IsSaturated N.toPrestructure kappa)
    (hsource :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure source target) :
    ∃ embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure,
      ∀ sort name, embedding sort (source sort name) = target sort name := by
  let initial := ofParameterSameType source target hsame
  obtain ⟨embedding, hextends⟩ :=
    initial.exists_elementaryEmbedding_extending hsaturated hsource
  refine ⟨embedding, ?_⟩
  intro sort name
  rw [hextends sort (source sort name)
    (ofParameterSameType_source_mem source target hsame sort name)]
  exact ofParameterSameType_target source target hsame sort name

/-- In a saturated structure small enough for its saturation cardinal, every
same-type correspondence between named parameters extends to an
automorphism. -/
theorem exists_automorphism_of_parameterSameType
    {kappa : Cardinal.{max u v w y}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hcarrier :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa)
    (source target : ∀ sort, Parameters sort → M.Carrier sort)
    (hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure M.toPrestructure source target) :
    ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
      ∀ sort name, automorphism sort (source sort name) = target sort name := by
  let initial := ofParameterSameType source target hsame
  obtain ⟨automorphism, hextends⟩ :=
    initial.exists_automorphism_extending hsaturated hcarrier
  refine ⟨automorphism, ?_⟩
  intro sort name
  rw [hextends sort (source sort name)
    (ofParameterSameType_source_mem source target hsame sort name)]
  exact ofParameterSameType_target source target hsame sort name

end CarrierSubsetPartialMap

/-- Strong `kappa`-homogeneity in formula-value form: every same-type pair of
small sortwise parameter interpretations is carried one to the other by an
automorphism. -/
def IsStronglyHomogeneous
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, y} L)
    (kappa : Cardinal.{max u v w y}) : Prop :=
  ∀ (Parameters : L.SortType → Type (max u v w y)),
    #(Σ sort, Parameters sort) < kappa →
    ∀ (source target : ∀ sort, Parameters sort → M.Carrier sort),
      ParameterInterpretationsHaveSameType
        M.toPrestructure M.toPrestructure source target →
      ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
        ∀ sort name, automorphism sort (source sort name) = target sort name

/-- A saturated structure whose total carrier is below the saturation
cardinal is strongly homogeneous. -/
theorem IsSaturated.isStronglyHomogeneous_of_small
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hcarrier :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa) :
    IsStronglyHomogeneous M kappa := by
  intro Parameters _hparameters source target hsame
  exact CarrierSubsetPartialMap.exists_automorphism_of_parameterSameType
    hsaturated hcarrier source target hsame

namespace IsStronglyHomogeneous

/-- Strong homogeneity at a larger cardinal implies strong homogeneity at
every smaller cardinal. -/
theorem mono
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, y} L}
    {kappa lambda : Cardinal.{max u v w y}}
    (hhomogeneous : IsStronglyHomogeneous M lambda)
    (hkl : kappa ≤ lambda) : IsStronglyHomogeneous M kappa := by
  intro Parameters hparameters source target hsame
  exact hhomogeneous Parameters (hparameters.trans_le hkl)
    source target hsame

/-- The formula-value definition implies BBHU Definition 7.11's
constant-expansion formulation. -/
theorem exists_isomorphism_of_elementarilyEquivalent
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    {Parameters : L.SortType → Type (max u v w y)}
    (hparameters : #(Σ sort, Parameters sort) < kappa)
    (source target : ∀ sort, Parameters sort → M.Carrier sort)
    (hequivalent : ParameterInterpretationsElementarilyEquivalent
      M.toPrestructure M.toPrestructure source target) :
    ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
      ∀ sort name, automorphism sort (source sort name) = target sort name :=
  hhomogeneous Parameters hparameters source target hequivalent.haveSameType

end IsStronglyHomogeneous

/-- A structure is `kappa`-universal when every elementarily equivalent
structure whose total carrier is below `kappa` embeds elementarily into it.
The common carrier universe is explicit in this first reusable endpoint. -/
def IsUniversal
    {L : Signature.{u, v, w}}
    (N : Structure.{u, v, w, y} L)
    (kappa : Cardinal.{max u v w y}) : Prop :=
  ∀ M : Structure.{u, v, w, y} L,
    ElementarilyEquivalent M.toPrestructure N.toPrestructure →
    #(Σ sort,
      ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
        M.toPrestructure sort) < kappa →
    Nonempty (ElementaryEmbedding M.toPrestructure N.toPrestructure)

/-- Saturation implies universality for small elementarily equivalent
structures. -/
theorem IsSaturated.isUniversal
    {L : Signature.{u, v, w}}
    {N : Structure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    (hsaturated : IsSaturated N.toPrestructure kappa) :
    IsUniversal N kappa := by
  intro M hequivalent hsource
  exact CarrierSubsetPartialMap.exists_elementaryEmbedding_of_isSaturated
    M N hequivalent hsaturated hsource

/-- An explicit universal-domain package for a theory.  Saturation,
homogeneity, the theory, and the controlling cardinal remain visible data;
they are never installed as global instances. -/
structure UniversalDomain
    (L : Signature.{u, v, w})
    (theory : Theory L)
    (kappa : Cardinal.{max u v w y}) where
  model : Structure.{u, v, w, y} L
  models : Theory.Models theory model.toPrestructure
  saturated : IsSaturated model.toPrestructure kappa
  stronglyHomogeneous : IsStronglyHomogeneous model kappa

namespace UniversalDomain

/-- The smallness predicate controlled by a universal domain's explicit
saturation cardinal. -/
def Small
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w y}}
    (_U : UniversalDomain.{u, v, w, y} L theory kappa)
    (Parameters : L.SortType → Type (max u v w y)) : Prop :=
  #(Σ sort, Parameters sort) < kappa

/-- Every explicit universal domain is universal for small elementarily
equivalent structures. -/
theorem isUniversal
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w y}}
    (U : UniversalDomain.{u, v, w, y} L theory kappa) :
    IsUniversal U.model kappa :=
  U.saturated.isUniversal

/-- A small saturated model of a theory carries the explicit universal-domain
package supplied by the two-sided theorem. -/
def ofSmallSaturated
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w y}}
    (M : Structure.{u, v, w, y} L)
    (hmodels : Theory.Models theory M.toPrestructure)
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hcarrier :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa) :
    UniversalDomain.{u, v, w, y} L theory kappa where
  model := M
  models := hmodels
  saturated := hsaturated
  stronglyHomogeneous := hsaturated.isStronglyHomogeneous_of_small hcarrier

end UniversalDomain

end

end ContinuousLogic
