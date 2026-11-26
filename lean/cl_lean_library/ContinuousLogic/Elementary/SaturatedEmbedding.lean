import ContinuousLogic.Elementary.ParameterExtension

/-!
# Saturated targets contain elementary copies of small equivalent structures

This module proves the one-sided elementary-embedding conclusion of BBHU
Proposition 7.12.  It first records the cardinal-controlled successor step for
arbitrarily and injectively named partial maps.  The maximal-map construction
then normalizes domains to literal subsets of the total many-sorted source
carrier.  Fresh elements are inserted using the existing saturated parameter
extension theorem, nonempty chains have coherent unions, and finite support
of formulas proves that those unions preserve the formula-value invariant.
Zorn's lemma therefore gives a total partial map, which is packaged as an
elementary embedding.
-/

namespace ContinuousLogic

noncomputable section

universe u v w y

open Cardinal

/-- Data for an injectively named partial elementary map. -/
structure InjectivelyNamedPartialMap
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, y} L)
    (N : Prestructure.{u, v, w, y} L) where
  Names : L.SortType → Type (max u v w y)
  source : ∀ sort, Names sort → M.Carrier sort
  target : ∀ sort, Names sort → N.Carrier sort
  source_injective : ∀ sort, Function.Injective (source sort)
  sameType : ParameterInterpretationsHaveSameType M N source target

namespace InjectivelyNamedPartialMap

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, y} L}
  {N : Prestructure.{u, v, w, y} L}

/-- Elementary equivalence initializes the construction with no names. -/
def empty (hequivalent : ElementarilyEquivalent M N) :
    InjectivelyNamedPartialMap M N where
  Names := fun _ ↦ ULift.{max u v w y} Empty
  source := fun _ name ↦ Empty.elim name.down
  target := fun _ name ↦ Empty.elim name.down
  source_injective := fun _ _ name ↦ Empty.elim name.down
  sameType := by
    intro arity domain formula names
    cases arity with
    | zero =>
        have hdomain : domain = Context.empty L := Subsingleton.elim _ _
        subst domain
        have hsourceAssignment :
            ((fun i ↦ Empty.elim (names i).down) :
              M.Assignment (Context.empty L)) =
              (fun i ↦ Fin.elim0 i) := Subsingleton.elim _ _
        have htargetAssignment :
            ((fun i ↦ Empty.elim (names i).down) :
              N.Assignment (Context.empty L)) =
              (fun i ↦ Fin.elim0 i) := Subsingleton.elim _ _
        rw [hsourceAssignment, htargetAssignment]
        exact hequivalent formula
    | succ arity =>
        exact Empty.elim (names 0).down

/-- Send every partial name to its universe-lifted source element. -/
def totalSourceName (p : InjectivelyNamedPartialMap M N) :
    (Σ sort, p.Names sort) →
      (Σ sort, ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y} M sort)
  | ⟨sort, name⟩ => ⟨sort, ULift.up (p.source sort name)⟩

/-- Injectivity of the source interpretation survives bundling all sorts. -/
theorem totalSourceName_injective (p : InjectivelyNamedPartialMap M N) :
    Function.Injective p.totalSourceName := by
  intro left right h
  rcases left with ⟨leftSort, leftName⟩
  rcases right with ⟨rightSort, rightName⟩
  have hsort : leftSort = rightSort := congrArg Sigma.fst h
  subst rightSort
  have hvalue :
      ULift.up (p.source leftSort leftName) =
        ULift.up (p.source leftSort rightName) := by
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  have hname : leftName = rightName :=
    p.source_injective leftSort (ULift.up_injective hvalue)
  subst rightName
  rfl

/-- The number of partial names is bounded by the total source carrier. -/
theorem nameCardinal_le_sourceCardinal
    (p : InjectivelyNamedPartialMap M N) :
    #(Σ sort, p.Names sort) ≤
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y} M sort) :=
  Cardinal.mk_le_of_injective p.totalSourceName_injective

/-- The one-variable context of a prescribed sort. -/
abbrev singletonContext (sort : L.SortType) : Context L 1 :=
  fun _ ↦ sort

/-- The assignment consisting of one prescribed element. -/
def singletonAssignment (sort : L.SortType) (value : M.Carrier sort) :
    M.Assignment (singletonContext sort) :=
  fun _ ↦ value

private theorem singletonVariable_subsingleton (sort other : L.SortType) :
    Subsingleton (Context.Variable (singletonContext sort) other) := by
  constructor
  intro left right
  cases left with
  | ofIndex i =>
      cases right with
      | ofIndex j =>
          have hij : i = j := Subsingleton.elim i j
          subst j
          rfl

private theorem extendSource_injective
    (p : InjectivelyNamedPartialMap M N)
    (sort : L.SortType) (value : M.Carrier sort)
    (hfresh : ∀ name : p.Names sort, p.source sort name ≠ value)
    (other : L.SortType) :
    Function.Injective
      (extendParameterInterpretation p.source
        (singletonAssignment sort value) other) := by
  intro left right hvalue
  cases left with
  | inl leftName =>
      cases right with
      | inl rightName =>
          exact congrArg Sum.inl (p.source_injective other hvalue)
      | inr rightVar =>
          cases rightVar with
          | ofIndex i =>
              exact (hfresh leftName (by simpa [singletonAssignment] using hvalue)).elim
  | inr leftVar =>
      cases right with
      | inl rightName =>
          cases leftVar with
          | ofIndex i =>
              exact (hfresh rightName
                (by simpa [singletonAssignment] using hvalue.symm)).elim
      | inr rightVar =>
          exact congrArg Sum.inr
            ((singletonVariable_subsingleton sort other).elim leftVar rightVar)

/-- Saturation adjoins one fresh source element while retaining injective
source names and the formula-value invariant. -/
theorem exists_extend_one
    {kappa : Cardinal.{max u v w y}}
    (p : InjectivelyNamedPartialMap M N)
    (hsaturated : IsSaturated N kappa)
    (hsource :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y} M sort) < kappa)
    (sort : L.SortType) (value : M.Carrier sort)
    (hfresh : ∀ name : p.Names sort, p.source sort name ≠ value) :
    ∃ extension : InjectivelyNamedPartialMap M N,
      extension.Names =
        ExtendedParameters p.Names (singletonContext sort) := by
  have hcard : #(Σ sort, p.Names sort) < kappa :=
    p.nameCardinal_le_sourceCardinal.trans_lt hsource
  obtain ⟨targetTuple, hsame⟩ :=
    hsaturated.exists_parameterExtension p.source p.target hcard p.sameType
      (singletonAssignment sort value)
  let extension : InjectivelyNamedPartialMap M N :=
    { Names := ExtendedParameters p.Names (singletonContext sort)
      source := extendParameterInterpretation p.source
        (singletonAssignment sort value)
      target := extendParameterInterpretation p.target targetTuple
      source_injective := extendSource_injective p sort value hfresh
      sameType := hsame }
  exact ⟨extension, rfl⟩

/-- Surjectivity of the source names turns an injectively named map into the
total elementary embedding required at the end of the iteration. -/
def elementaryEmbedding_of_source_surjective
    (M : Structure.{u, v, w, y} L)
    (N : Structure.{u, v, w, y} L)
    (p : InjectivelyNamedPartialMap M.toPrestructure N.toPrestructure)
    (hsource : ∀ sort, Function.Surjective (p.source sort)) :
    ElementaryEmbedding M.toPrestructure N.toPrestructure := by
  let inverse : ∀ sort, M.Carrier sort → p.Names sort :=
    fun sort value ↦ Classical.choose (hsource sort value)
  have hinverse : ∀ sort value, p.source sort (inverse sort value) = value :=
    fun sort value ↦ Classical.choose_spec (hsource sort value)
  let target : ∀ sort, M.Carrier sort → N.Carrier sort :=
    fun sort value ↦ p.target sort (inverse sort value)
  have hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure (fun _ value ↦ value) target := by
    have hreindexed : ParameterInterpretationsHaveSameType
        M.toPrestructure N.toPrestructure
          (fun sort value ↦ p.source sort (inverse sort value)) target :=
      ParameterInterpretationsHaveSameType.reindex p.sameType inverse
    intro arity domain formula names
    simpa only [target, hinverse] using hreindexed formula names
  exact elementaryEmbeddingOfParameterSameType M N target hsame

end InjectivelyNamedPartialMap

/-! ## Source-subset normalization and maximal maps -/

/-- The total many-sorted carrier, used so adjoining one source element does
not require decidable equality on the sort type. -/
abbrev TotalCarrier {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, y} L) :=
  Σ sort, M.Carrier sort

/-- A partial map normalized so its names are literally a subset of the
source carrier.  This is the stable representation used for chain unions.
-/
structure CarrierSubsetPartialMap
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, y} L)
    (N : Prestructure.{u, v, w, y} L) where
  domain : Set (TotalCarrier M)
  target : ∀ sort,
    ULift.{max u v w y}
      { value : M.Carrier sort //
        (⟨sort, value⟩ : TotalCarrier M) ∈ domain } →
      N.Carrier sort
  sameType : ParameterInterpretationsHaveSameType M N
    (fun _ value ↦ value.down.1) target

namespace CarrierSubsetPartialMap

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, y} L}
  {N : Prestructure.{u, v, w, y} L}

/-- Elementary equivalence gives the empty normalized partial map. -/
def empty (hequivalent : ElementarilyEquivalent M N) :
    CarrierSubsetPartialMap M N where
  domain := ∅
  target := fun _ name ↦ False.elim (by simpa using name.down.2)
  sameType := by
    intro arity domain formula names
    cases arity with
    | zero =>
        have hdomain : domain = Context.empty L := Subsingleton.elim _ _
        subst domain
        have hsourceAssignment :
            ((fun i ↦ names i |>.down.1) :
              M.Assignment (Context.empty L)) =
              (fun i ↦ Fin.elim0 i) := Subsingleton.elim _ _
        have htargetAssignment :
            ((fun i ↦ False.elim (by simpa using (names i).down.2)) :
              N.Assignment (Context.empty L)) =
              (fun i ↦ Fin.elim0 i) := Subsingleton.elim _ _
        rw [hsourceAssignment, htargetAssignment]
        exact hequivalent formula
    | succ arity =>
        exact False.elim (by simpa using (names 0).down.2)

/-- Typed names cut out by a normalized source-carrier domain. -/
abbrev Names (p : CarrierSubsetPartialMap M N) (sort : L.SortType) :=
  ULift.{max u v w y}
    { value : M.Carrier sort //
      (⟨sort, value⟩ : TotalCarrier M) ∈ p.domain }

/-- The normalized domain names inject into the lifted total source. -/
def totalSourceName (p : CarrierSubsetPartialMap M N) :
    (Σ sort, p.Names sort) →
      (Σ sort, ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y} M sort)
  | ⟨sort, name⟩ => ⟨sort, ULift.up name.down.1⟩

theorem totalSourceName_injective (p : CarrierSubsetPartialMap M N) :
    Function.Injective p.totalSourceName := by
  intro left right h
  rcases left with ⟨leftSort, leftName⟩
  rcases right with ⟨rightSort, rightName⟩
  have hsort : leftSort = rightSort := congrArg Sigma.fst h
  subst rightSort
  have hvalue : ULift.up leftName.down.1 = ULift.up rightName.down.1 :=
    eq_of_heq (Sigma.ext_iff.mp h).2
  have hname : leftName = rightName :=
    ULift.down_injective (Subtype.ext (ULift.up_injective hvalue))
  subst rightName
  rfl

theorem nameCardinal_le_sourceCardinal
    (p : CarrierSubsetPartialMap M N) :
    #(Σ sort, p.Names sort) ≤
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y} M sort) :=
  Cardinal.mk_le_of_injective p.totalSourceName_injective

/-- Transport a typed domain name along inclusion of normalized domains. -/
def mapName {p q : CarrierSubsetPartialMap M N}
    (hdom : p.domain ⊆ q.domain) : ∀ sort, p.Names sort → q.Names sort :=
  fun _ name ↦ ULift.up ⟨name.down.1, hdom name.down.2⟩

/-- `q` extends `p` when its domain contains that of `p` and its target
interpretation restricts to the old one. -/
def Extends (p q : CarrierSubsetPartialMap M N) : Prop :=
  ∃ hdom : p.domain ⊆ q.domain,
    ∀ sort name, q.target sort (mapName hdom sort name) = p.target sort name

theorem Extends.refl (p : CarrierSubsetPartialMap M N) : p.Extends p := by
  refine ⟨Set.Subset.rfl, ?_⟩
  intro sort name
  have hname : mapName Set.Subset.rfl sort name = name := by
    apply ULift.down_injective
    apply Subtype.ext
    rfl
  rw [hname]

theorem Extends.trans {p q r : CarrierSubsetPartialMap M N}
    (hpq : p.Extends q) (hqr : q.Extends r) : p.Extends r := by
  rcases hpq with ⟨hpq, htargetPQ⟩
  rcases hqr with ⟨hqr, htargetQR⟩
  refine ⟨hpq.trans hqr, ?_⟩
  intro sort name
  have hname : mapName (hpq.trans hqr) sort name =
      mapName hqr sort (mapName hpq sort name) := by
    apply ULift.down_injective
    apply Subtype.ext
    rfl
  rw [hname]
  exact (htargetQR sort (mapName hpq sort name)).trans
    (htargetPQ sort name)

theorem Extends.domain_subset {p q : CarrierSubsetPartialMap M N}
    (hpq : p.Extends q) : p.domain ⊆ q.domain :=
  Classical.choose hpq

/-- A typed name for a particular member of a normalized domain. -/
def nameOfMem (p : CarrierSubsetPartialMap M N) (sort : L.SortType)
    (value : M.Carrier sort)
    (hmem : (⟨sort, value⟩ : TotalCarrier M) ∈ p.domain) : p.Names sort :=
  ULift.up ⟨value, hmem⟩

/-- Extensions agree on any old source element, independently of the proof
that it belongs to each normalized domain. -/
theorem target_nameOfMem_eq_of_extends
    {p q : CarrierSubsetPartialMap M N} (hpq : p.Extends q)
    (sort : L.SortType) (value : M.Carrier sort)
    (hp : (⟨sort, value⟩ : TotalCarrier M) ∈ p.domain)
    (hq : (⟨sort, value⟩ : TotalCarrier M) ∈ q.domain) :
    q.target sort (q.nameOfMem sort value hq) =
      p.target sort (p.nameOfMem sort value hp) := by
  rcases hpq with ⟨hdom, htarget⟩
  have hname : q.nameOfMem sort value hq =
      mapName hdom sort (p.nameOfMem sort value hp) := by
    apply ULift.down_injective
    apply Subtype.ext
    rfl
  rw [hname]
  exact htarget sort (p.nameOfMem sort value hp)

/-- Union of the normalized source domains in a chain. -/
def chainDomain (c : Set (CarrierSubsetPartialMap M N)) :
    Set (TotalCarrier M) :=
  { value | ∃ p ∈ c, value ∈ p.domain }

/-- A chosen chain stage containing a given name in the union domain. -/
def chainStage (c : Set (CarrierSubsetPartialMap M N))
    (sort : L.SortType)
    (name : ULift.{max u v w y} { value : M.Carrier sort //
      (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c }) :
    CarrierSubsetPartialMap M N :=
  Classical.choose name.down.2

theorem chainStage_mem (c : Set (CarrierSubsetPartialMap M N))
    (sort : L.SortType)
    (name : ULift.{max u v w y} { value : M.Carrier sort //
      (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c }) :
    chainStage c sort name ∈ c :=
  (Classical.choose_spec name.down.2).1

theorem chainStage_contains (c : Set (CarrierSubsetPartialMap M N))
    (sort : L.SortType)
    (name : ULift.{max u v w y} { value : M.Carrier sort //
      (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c }) :
    (⟨sort, name.down.1⟩ : TotalCarrier M) ∈
      (chainStage c sort name).domain :=
  (Classical.choose_spec name.down.2).2

/-- The target value in a chain union, read at one chosen containing stage. -/
def chainTarget (c : Set (CarrierSubsetPartialMap M N)) :
    ∀ sort,
      ULift.{max u v w y} { value : M.Carrier sort //
        (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c } →
        N.Carrier sort :=
  fun sort name ↦
    let p := chainStage c sort name
    p.target sort
      (p.nameOfMem sort name.down.1 (chainStage_contains c sort name))

/-- The chosen value of a chain union agrees with every containing stage. -/
theorem chainTarget_eq_stage
    {c : Set (CarrierSubsetPartialMap M N)}
    (hc : IsChain Extends c)
    (p : CarrierSubsetPartialMap M N) (hp : p ∈ c)
    (sort : L.SortType) (value : M.Carrier sort)
    (hvalue : (⟨sort, value⟩ : TotalCarrier M) ∈ p.domain)
    (hunion : (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c) :
    chainTarget c sort (ULift.up ⟨value, hunion⟩) =
      p.target sort (p.nameOfMem sort value hvalue) := by
  let chosen := chainStage c sort (ULift.up ⟨value, hunion⟩)
  have hchosen : chosen ∈ c :=
    chainStage_mem c sort (ULift.up ⟨value, hunion⟩)
  have hcomparable : chosen.Extends p ∨ p.Extends chosen := by
    by_cases heq : chosen = p
    · exact Or.inl (heq ▸ Extends.refl chosen)
    · exact hc hchosen hp heq
  rcases hcomparable with hchosenP | hpChosen
  · have htarget := (target_nameOfMem_eq_of_extends hchosenP sort value
      (chainStage_contains c sort (ULift.up ⟨value, hunion⟩)) hvalue).symm
    simpa only [chainTarget, chosen] using htarget
  · have htarget := target_nameOfMem_eq_of_extends hpChosen sort value hvalue
      (chainStage_contains c sort (ULift.up ⟨value, hunion⟩))
    simpa only [chainTarget, chosen] using htarget

/-- Finitely many union-domain names occur together in one chain stage. -/
theorem exists_stage_assignment
    {c : Set (CarrierSubsetPartialMap M N)}
    (hc : IsChain Extends c) (hne : c.Nonempty) :
    ∀ {arity : ℕ} {domain : Context L arity}
      (names : Assignment
        (fun sort ↦ ULift.{max u v w y} { value : M.Carrier sort //
          (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c }) domain),
      ∃ p ∈ c, ∀ i,
        (⟨domain i, (names i).down.1⟩ : TotalCarrier M) ∈ p.domain := by
  intro arity
  induction arity with
  | zero =>
      intro domain names
      obtain ⟨p, hp⟩ := hne
      exact ⟨p, hp, fun i ↦ Fin.elim0 i⟩
  | succ arity induction =>
      intro domain names
      let tailDomain : Context L arity := fun i ↦ domain i.succ
      let tailNames : Assignment
          (fun sort ↦ ULift.{max u v w y} { value : M.Carrier sort //
            (⟨sort, value⟩ : TotalCarrier M) ∈ chainDomain c })
          tailDomain :=
        fun i ↦ names i.succ
      obtain ⟨tailStage, htailStage, htail⟩ := induction tailNames
      obtain ⟨headStage, hheadStage, hhead⟩ := (names 0).down.2
      by_cases heq : tailStage = headStage
      · subst headStage
        exact ⟨tailStage, htailStage, fun i ↦
          Fin.cases hhead (fun j ↦ htail j) i⟩
      · rcases hc htailStage hheadStage heq with htailHead | hheadTail
        · exact ⟨headStage, hheadStage, fun i ↦
            Fin.cases hhead
              (fun j ↦ htailHead.domain_subset (htail j)) i⟩
        · exact ⟨tailStage, htailStage, fun i ↦
            Fin.cases (hheadTail.domain_subset hhead)
              (fun j ↦ htail j) i⟩

/-- A nonempty chain has a coherent normalized upper bound. -/
def chainUnion
    (c : Set (CarrierSubsetPartialMap M N))
    (hc : IsChain Extends c) (hne : c.Nonempty) :
    CarrierSubsetPartialMap M N where
  domain := chainDomain c
  target := chainTarget c
  sameType := by
    intro arity domain formula names
    obtain ⟨p, hp, hcontains⟩ := exists_stage_assignment hc hne names
    let stageNames : Assignment p.Names domain :=
      fun i ↦ p.nameOfMem (domain i) (names i).down.1 (hcontains i)
    have hstage := p.sameType formula stageNames
    have htarget :
        (fun i ↦ chainTarget c (domain i) (names i)) =
          (fun i ↦ p.target (domain i) (stageNames i)) := by
      funext i
      exact chainTarget_eq_stage hc p hp (domain i) (names i).down.1
        (hcontains i) (names i).down.2
    rw [htarget]
    exact hstage

theorem extends_chainUnion
    {c : Set (CarrierSubsetPartialMap M N)}
    (hc : IsChain Extends c) (hne : c.Nonempty)
    {p : CarrierSubsetPartialMap M N} (hp : p ∈ c) :
    p.Extends (chainUnion c hc hne) := by
  let hdom : p.domain ⊆ (chainUnion c hc hne).domain := by
    intro value hvalue
    exact ⟨p, hp, hvalue⟩
  refine ⟨hdom, ?_⟩
  intro sort name
  exact chainTarget_eq_stage hc p hp sort name.down.1 name.down.2
    (hdom name.down.2)

/-- Reassociate a name in the inserted source subset with either an old name
or the new singleton coordinate. -/
def insertReindex (p : CarrierSubsetPartialMap M N)
    (sort : L.SortType) (value : M.Carrier sort) :
    ∀ other,
      ULift.{max u v w y} { otherValue : M.Carrier other //
        (⟨other, otherValue⟩ : TotalCarrier M) ∈
          Set.insert ⟨sort, value⟩ p.domain } →
        ExtendedParameters p.Names
          (InjectivelyNamedPartialMap.singletonContext sort) other := by
  intro other name
  classical
  by_cases hnew :
      (⟨other, name.down.1⟩ : TotalCarrier M) = ⟨sort, value⟩
  · have hsort : other = sort := congrArg Sigma.fst hnew
    subst other
    exact .inr (.ofIndex 0)
  · exact .inl (ULift.up ⟨name.down.1,
      (Set.mem_insert_iff.mp name.down.2).resolve_left hnew⟩)

private theorem insertReindex_source
    (p : CarrierSubsetPartialMap M N)
    (sort : L.SortType) (value : M.Carrier sort)
    (other : L.SortType)
    (name : ULift.{max u v w y} { otherValue : M.Carrier other //
      (⟨other, otherValue⟩ : TotalCarrier M) ∈
        Set.insert ⟨sort, value⟩ p.domain }) :
    extendParameterInterpretation
        (fun oldSort (oldName : p.Names oldSort) ↦ oldName.down.1)
        (InjectivelyNamedPartialMap.singletonAssignment sort value)
        other (p.insertReindex sort value other name) = name.down.1 := by
  classical
  by_cases hnew :
      (⟨other, name.down.1⟩ : TotalCarrier M) = ⟨sort, value⟩
  · have hsort : other = sort := congrArg Sigma.fst hnew
    subst other
    have hvalue : name.down.1 = value :=
      eq_of_heq (Sigma.ext_iff.mp hnew).2
    simpa [insertReindex, hnew,
      InjectivelyNamedPartialMap.singletonAssignment] using hvalue.symm
  · simp [insertReindex, hnew]
    rfl

/-- The existing sum-of-names successor theorem normalizes back to insertion
of one element into the literal source subset. -/
theorem exists_insert_one
    {kappa : Cardinal.{max u v w y}}
    (p : CarrierSubsetPartialMap M N)
    (hsaturated : IsSaturated N kappa)
    (hsource :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y} M sort) < kappa)
    (sort : L.SortType) (value : M.Carrier sort) :
    (⟨sort, value⟩ : TotalCarrier M) ∉ p.domain →
    ∃ extension : CarrierSubsetPartialMap M N,
      extension.domain = Set.insert ⟨sort, value⟩ p.domain ∧
        p.Extends extension := by
  intro hfresh
  have hcard : #(Σ sort, p.Names sort) < kappa :=
    p.nameCardinal_le_sourceCardinal.trans_lt hsource
  obtain ⟨targetTuple, hsame⟩ :=
    hsaturated.exists_parameterExtension
      (fun nameSort (name : p.Names nameSort) ↦ name.down.1)
      p.target hcard p.sameType
      (InjectivelyNamedPartialMap.singletonAssignment sort value)
  let target : ∀ other,
      ULift.{max u v w y} { otherValue : M.Carrier other //
        (⟨other, otherValue⟩ : TotalCarrier M) ∈
          Set.insert ⟨sort, value⟩ p.domain } → N.Carrier other :=
    fun other name ↦
      extendParameterInterpretation p.target targetTuple other
        (p.insertReindex sort value other name)
  have hnormalized : ParameterInterpretationsHaveSameType M N
      (fun _ name ↦ name.down.1) target := by
    have hreindexed : ParameterInterpretationsHaveSameType M N
        (fun other name ↦
          extendParameterInterpretation
            (fun nameSort (oldName : p.Names nameSort) ↦ oldName.down.1)
            (InjectivelyNamedPartialMap.singletonAssignment sort value)
            other (p.insertReindex sort value other name)) target :=
      ParameterInterpretationsHaveSameType.reindex hsame
        (p.insertReindex sort value)
    intro arity domain formula names
    have hvalue := hreindexed formula names
    simpa only [target, insertReindex_source] using hvalue
  let extension : CarrierSubsetPartialMap M N :=
    { domain := Set.insert ⟨sort, value⟩ p.domain
      target := target
      sameType := hnormalized }
  refine ⟨extension, rfl, ?_⟩
  let hdom : p.domain ⊆ extension.domain := Set.subset_insert _ _
  refine ⟨hdom, ?_⟩
  intro other name
  have hnotNew :
      (⟨other, name.down.1⟩ : TotalCarrier M) ≠ ⟨sort, value⟩ := by
    intro heq
    apply hfresh
    rw [← heq]
    exact name.down.2
  change extendParameterInterpretation p.target targetTuple other
      (p.insertReindex sort value other (mapName hdom other name)) =
    p.target other name
  simp [insertReindex, mapName, hnotNew]
  rfl

/-- A normalized map whose domain is the whole source carrier yields an
elementary embedding. -/
def elementaryEmbedding_of_domain_eq_univ
    (M : Structure.{u, v, w, y} L)
    (N : Structure.{u, v, w, y} L)
    (p : CarrierSubsetPartialMap M.toPrestructure N.toPrestructure)
    (hfull : p.domain = Set.univ) :
    ElementaryEmbedding M.toPrestructure N.toPrestructure := by
  let fullName : ∀ sort, M.Carrier sort → p.Names sort :=
    fun sort value ↦ ULift.up ⟨value, by rw [hfull]; trivial⟩
  let target : ∀ sort, M.Carrier sort → N.Carrier sort :=
    fun sort value ↦ p.target sort (fullName sort value)
  have hsame : ParameterInterpretationsHaveSameType
      M.toPrestructure N.toPrestructure (fun _ value ↦ value) target := by
    intro arity domain formula names
    simpa only [target, fullName] using
      p.sameType formula (fun i ↦ fullName (domain i) (names i))
  exact elementaryEmbeddingOfParameterSameType M N target hsame

/-- BBHU Proposition 7.12's one-sided conclusion: an elementarily equivalent
structure whose whole carrier is smaller than the saturation cardinal embeds
elementarily into the saturated target. -/
theorem exists_elementaryEmbedding_of_isSaturated
    (M : Structure.{u, v, w, y} L)
    (N : Structure.{u, v, w, y} L)
    {kappa : Cardinal.{max u v w y}}
    (hequivalent : ElementarilyEquivalent M.toPrestructure N.toPrestructure)
    (hsaturated : IsSaturated N.toPrestructure kappa)
    (hsource :
      #(Σ sort,
        ElementaryEmbedding.LiftedSourceNames.{u, v, w, y, y}
          M.toPrestructure sort) < kappa) :
    Nonempty (ElementaryEmbedding M.toPrestructure N.toPrestructure) := by
  let _ : Nonempty
      (CarrierSubsetPartialMap M.toPrestructure N.toPrestructure) :=
    ⟨empty hequivalent⟩
  have hzorn : ∃ maximal :
      CarrierSubsetPartialMap M.toPrestructure N.toPrestructure,
      ∀ extension, maximal.Extends extension → extension.Extends maximal := by
    apply exists_maximal_of_nonempty_chains_bounded
    · intro c hc hne
      exact ⟨chainUnion c hc hne,
        fun _ hp ↦ extends_chainUnion hc hne hp⟩
    · exact fun hab hbc ↦ Extends.trans hab hbc
  obtain ⟨maximal, hmaximal⟩ := hzorn
  have hfull : maximal.domain = Set.univ := by
    apply Set.eq_univ_of_forall
    intro sourceValue
    rcases sourceValue with ⟨sort, value⟩
    by_contra hmem
    obtain ⟨extension, hdomain, hextends⟩ :=
      maximal.exists_insert_one hsaturated hsource sort value hmem
    have hreverse : extension.Extends maximal := hmaximal extension hextends
    apply hmem
    exact hreverse.domain_subset (by rw [hdomain]; exact Set.mem_insert _ _)
  exact ⟨elementaryEmbedding_of_domain_eq_univ M N maximal hfull⟩

end CarrierSubsetPartialMap

end

end ContinuousLogic
