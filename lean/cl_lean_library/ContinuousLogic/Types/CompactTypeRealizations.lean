import ContinuousLogic.Types.CompactZeroSet
import ContinuousLogic.Types.TypeAutomorphism

/-!
# Compact complete-type realization sets

This module proves the converse direction of BBHU Exercise 10.8.  Compactness
of a complete one-type realization set in a sufficiently saturated structure
produces, at each metric scale, a finite fragment of the complete rational
type that forces proximity to the full fibre.  Decaying finite-violation
predicates combine those fragments into one definable zero set.  BBHU
Proposition 10.6 then makes the compact fibre definable, yielding algebraicity
and the equivalent compact-automorphism-orbit characterization.
-/

namespace ContinuousLogic

noncomputable section

open Set Cardinal

universe u v w x z

namespace ParameterizedFormulaCondition

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- The nonnegative violation of a parameterized rational condition, retaining
the same typed sources. -/
def violationParameterizedFormula
    (condition : ParameterizedFormulaCondition L Parameters domain) :
    ParameterizedFormula L Parameters domain where
  formulaArity := condition.formulaArity
  formulaDomain := condition.formulaDomain
  source := condition.source
  formula := condition.condition.violationFormula

@[simp]
theorem value_violationParameterizedFormula
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    condition.violationParameterizedFormula.value M parameter tuple =
      condition.condition.violationFormula.realize M
        (condition.assignment M parameter tuple) :=
  rfl

end ParameterizedFormulaCondition

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- The maximum violation predicate of finitely many rational conditions. -/
noncomputable def ofFiniteConditions {count : ℕ}
    (conditions : Fin count →
      ParameterizedFormulaCondition L Parameters domain) :
    StructureDefinablePredicate L Parameters domain M parameter :=
  finiteSup fun i ↦ ofFormula (conditions i).violationParameterizedFormula

@[simp]
theorem ofFiniteConditions_eq_trueValue_iff {count : ℕ}
    (conditions : Fin count →
      ParameterizedFormulaCondition L Parameters domain)
    (tuple : M.Assignment domain) :
    ofFiniteConditions (M := M) (parameter := parameter) conditions tuple =
        trueValue ↔
      ∀ i, (conditions i).SatisfiedBy M parameter tuple := by
  change (Finset.univ.sup fun i ↦
      (ofFormula (conditions i).violationParameterizedFormula :
        StructureDefinablePredicate L Parameters domain M parameter) tuple) =
      (⊥ : TruthValue) ↔ _
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    change (conditions i).condition.violationFormula.realize M
      ((conditions i).assignment M parameter tuple) = trueValue at hi
    exact ((conditions i).condition.violationFormula_realize_eq_trueValue_iff
      M ((conditions i).assignment M parameter tuple)).mp hi
  · intro h i _
    change (conditions i).condition.violationFormula.realize M
      ((conditions i).assignment M parameter tuple) = trueValue
    exact ((conditions i).condition.violationFormula_realize_eq_trueValue_iff
      M ((conditions i).assignment M parameter tuple)).mpr (h i)

end StructureDefinablePredicate

/-- Compactness and saturation isolate, at every positive metric scale, a
finite fragment of a complete one-type whose realizations are already close
to the full realization set. -/
theorem exists_finite_completeType_forces_close_to_compact_pointTypeRealizations
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hcompact : IsCompact (pointTypeRealizations M A sort point))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ fragment : Finset (ParameterizedFormulaCondition L
        (LiftedSubsetNames M A) (Context.singleton sort)),
      (∀ condition ∈ fragment,
        condition ∈ TuplePartialType.completeType M.toPrestructure
          (liftedSubsetParameter M A)
          (M.toPrestructure.singletonAssignment sort point)) ∧
      ∀ value : M.Carrier sort,
        (∀ condition ∈ fragment,
          condition.SatisfiedBy M.toPrestructure
            (liftedSubsetParameter M A)
            (M.toPrestructure.singletonAssignment sort value)) →
        (normalizedSetDistance M.toPrestructure sort
          (pointTypeRealizations M A sort point) value : ℝ) < ε := by
  classical
  by_contra hfailure
  push Not at hfailure
  let realizationSet := pointTypeRealizations M A sort point
  have hnonempty : realizationSet.Nonempty := by
    refine ⟨point, ?_⟩
    change TuplesHaveSameTypeOver M A (Context.singleton sort)
      (M.toPrestructure.singletonAssignment sort point)
      (M.toPrestructure.singletonAssignment sort point)
    rfl
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  obtain ⟨q, hqpos, hqη⟩ := exists_rat_btwn hη
  have hqone : (q : ℝ) ≤ 1 := by
    exact (hqη.trans_le (min_le_right _ _) |>.trans_le (by norm_num)).le
  let threshold : RationalTruthValue := ⟨q, by
    constructor
    · exact_mod_cast hqpos.le
    · exact_mod_cast hqone⟩
  have hradius : 0 < (L.metricBound sort : ℝ) * (q : ℝ) := by
    exact mul_pos (by exact_mod_cast L.metricBound_pos sort) hqpos
  obtain ⟨net, hnet_subset, hnet_finite, hcover⟩ :=
    hcompact.finite_cover_balls hradius
  letI : Fintype net := hnet_finite.fintype
  let netEquiv : net ≃ Fin (Fintype.card net) := Fintype.equivFin net
  let netDomain : Context L (Fintype.card net) := fun _ ↦ sort
  let netTuple : M.toPrestructure.Assignment netDomain :=
    fun i ↦ (netEquiv.symm i).1
  let Parameters := LiftedSubsetNames M A
  let parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort := liftedSubsetParameter M A
  let sourceTuple := M.toPrestructure.singletonAssignment sort point
  let sourceType : TuplePartialType L Parameters (Context.singleton sort) :=
    TuplePartialType.completeType M.toPrestructure parameter sourceTuple
  let extendedParameter := extendParameterInterpretation parameter netTuple
  let distanceCondition (i : Fin (Fintype.card net)) :
      ParameterizedFormulaCondition L
        (ExtendedParameters Parameters netDomain) (Context.singleton sort) :=
    ParameterizedFormula.pointDistanceLowerCondition
      (Sum.inr (Context.Variable.ofIndex i)) threshold
  let extendedType : TuplePartialType L
      (ExtendedParameters Parameters netDomain) (Context.singleton sort) :=
    { condition |
      (∃ original ∈ sourceType,
        condition = original.reindexParameters (fun _ name ↦ Sum.inl name)) ∨
      ∃ i, condition = distanceCondition i }
  have hextendedSmall : #(Σ parameterSort,
      ExtendedParameters Parameters netDomain parameterSort) < kappa :=
    extendedParameters_small netDomain hinfinite hsmall
  have hextendedFinite : extendedType.FinitelySatisfiableIn
      M.toPrestructure extendedParameter := by
    intro fragment hfragment
    let typeFragment := fragment.filter fun condition ↦
      ∃ original ∈ sourceType,
        condition = original.reindexParameters (fun _ name ↦ Sum.inl name)
    let TypeMember := { condition // condition ∈ typeFragment }
    let enumeration : Fin (Fintype.card TypeMember) ≃ TypeMember :=
      (Fintype.equivFin TypeMember).symm
    have hrepresentation (i : Fin (Fintype.card TypeMember)) :
        ∃ original ∈ sourceType,
          (enumeration i).1 =
            original.reindexParameters (fun _ name ↦ Sum.inl name) :=
      (Finset.mem_filter.mp (enumeration i).2).2
    let original (i : Fin (Fintype.card TypeMember)) :
        ParameterizedFormulaCondition L Parameters (Context.singleton sort) :=
      Classical.choose (hrepresentation i)
    have horiginalType (i : Fin (Fintype.card TypeMember)) :
        original i ∈ sourceType :=
      (Classical.choose_spec (hrepresentation i)).1
    have henumeration (i : Fin (Fintype.card TypeMember)) :
        (enumeration i).1 =
          (original i).reindexParameters (fun _ name ↦ Sum.inl name) :=
      (Classical.choose_spec (hrepresentation i)).2
    let sourceFragment : Finset
        (ParameterizedFormulaCondition L Parameters (Context.singleton sort)) :=
      Finset.univ.image original
    have hsourceFragment : ∀ condition ∈ sourceFragment,
        condition ∈ sourceType := by
      intro condition hcondition
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcondition
      exact horiginalType i
    obtain ⟨value, hsatisfies, hfar⟩ :=
      hfailure sourceFragment hsourceFragment
    refine ⟨M.toPrestructure.singletonAssignment sort value, ?_⟩
    intro condition hcondition
    rcases hfragment condition hcondition with htype | hdistance
    · obtain ⟨sourceCondition, hsourceCondition, hconditionEq⟩ := htype
      let member : TypeMember :=
        ⟨condition, Finset.mem_filter.mpr
          ⟨hcondition, sourceCondition, hsourceCondition, hconditionEq⟩⟩
      let i : Fin (Fintype.card TypeMember) := enumeration.symm member
      have hi : enumeration i = member := enumeration.apply_symm_apply member
      have hvalue := hsatisfies (original i) (by
        apply Finset.mem_image.mpr
        exact ⟨i, Finset.mem_univ i, rfl⟩)
      have hreindexed :=
        (ParameterizedFormulaCondition.satisfiedBy_reindexParameters
          (original i) (fun _ name ↦ Sum.inl name)
          M.toPrestructure extendedParameter
          (M.toPrestructure.singletonAssignment sort value)).mpr hvalue
      have hsameCondition : condition =
          (original i).reindexParameters (fun _ name ↦ Sum.inl name) := by
        calc
          condition = (enumeration i).1 := by
            exact (congrArg Subtype.val hi).symm
          _ = _ := henumeration i
      rw [hsameCondition]
      exact hreindexed
    · obtain ⟨i, rfl⟩ := hdistance
      rw [ParameterizedFormula.pointDistanceLowerCondition_satisfiedBy_iff]
      change (q : ℝ) ≤ normalizedDistance M.toPrestructure sort value
        (netTuple i)
      have hnetPoint : netTuple i ∈ realizationSet := by
        exact hnet_subset (netEquiv.symm i).2
      have hqε : (q : ℝ) < ε :=
        hqη.trans_le (min_le_left _ _) |>.trans (half_lt_self hε)
      exact hqε.le.trans (hfar.trans
        (normalizedSetDistance_le_normalizedDistance M.toPrestructure sort
          hnonempty value hnetPoint))
  obtain ⟨tuple, htuple⟩ := hsaturated
    (ExtendedParameters Parameters netDomain) extendedParameter
    hextendedSmall 1 (Context.singleton sort) extendedType hextendedFinite
  have hsourceRealized : sourceType.RealizedBy M.toPrestructure parameter tuple := by
    intro condition hcondition
    have hsatisfied := htuple
      (condition.reindexParameters (fun _ name ↦ Sum.inl name))
      (Or.inl ⟨condition, hcondition, rfl⟩)
    exact (ParameterizedFormulaCondition.satisfiedBy_reindexParameters
      condition (fun _ name ↦ Sum.inl name) M.toPrestructure
      extendedParameter tuple).mp hsatisfied
  have hsame : ParameterizedTuplesHaveSameType
      M.toPrestructure M.toPrestructure parameter parameter sourceTuple tuple :=
    ParameterizedTuplesHaveSameType.of_satisfiedBy_imp
      (fun condition hcondition ↦ hsourceRealized condition hcondition)
  have htupleEq : tuple =
      M.toPrestructure.singletonAssignment sort (tuple 0) := by
    funext i
    fin_cases i
    rfl
  have htupleMem : tuple 0 ∈ realizationSet := by
    change TuplesHaveSameTypeOver M A (Context.singleton sort)
      sourceTuple (M.toPrestructure.singletonAssignment sort (tuple 0))
    rw [tuplesHaveSameTypeOver_iff]
    rw [← htupleEq]
    exact hsame
  obtain ⟨nearby, hnearbyMem, hnearby⟩ := by
    simpa only [Set.mem_iUnion, exists_prop] using hcover htupleMem
  let netPoint : net := ⟨nearby, hnearbyMem⟩
  let i : Fin (Fintype.card net) := netEquiv netPoint
  have hnetTuple : netTuple i = nearby := by
    change (netEquiv.symm (netEquiv netPoint)).1 = nearby
    rw [netEquiv.symm_apply_apply]
  have hiSatisfied := htuple (distanceCondition i) (Or.inr ⟨i, rfl⟩)
  simp only [distanceCondition,
    ParameterizedFormula.pointDistanceLowerCondition_satisfiedBy_iff] at hiSatisfied
  change (q : ℝ) ≤
    (normalizedDistance M.toPrestructure sort (tuple 0) (netTuple i) : ℝ)
      at hiSatisfied
  have hcloseNormalized :
      (normalizedDistance M.toPrestructure sort (tuple 0) nearby : ℝ) < q := by
    simp only [normalizedDistance_coe, NNReal.coe_div]
    rw [div_lt_iff₀ (by exact_mod_cast L.metricBound_pos sort)]
    simpa [nndist_dist, mul_comm] using hnearby
  rw [hnetTuple] at hiSatisfied
  exact (not_le_of_gt hcloseNormalized) hiSatisfied

/-- In a sufficiently saturated structure, a compact complete one-type
realization set is a zero set over its original parameter base. -/
theorem isZeroSetOver_pointTypeRealizations_of_isCompact
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hcompact : IsCompact (pointTypeRealizations M A sort point)) :
    IsZeroSetOver M.toPrestructure A (Context.singleton sort)
      {tuple | tuple 0 ∈ pointTypeRealizations M A sort point} := by
  classical
  let Condition := ParameterizedFormulaCondition L
    (LiftedSubsetNames M A) (Context.singleton sort)
  have hexists (n : ℕ) : ∃ fragment : Finset Condition,
      (∀ condition ∈ fragment,
        condition ∈ TuplePartialType.completeType M.toPrestructure
          (liftedSubsetParameter M A)
          (M.toPrestructure.singletonAssignment sort point)) ∧
      ∀ value : M.Carrier sort,
        (∀ condition ∈ fragment,
          condition.SatisfiedBy M.toPrestructure
            (liftedSubsetParameter M A)
            (M.toPrestructure.singletonAssignment sort value)) →
        (normalizedSetDistance M.toPrestructure sort
          (pointTypeRealizations M A sort point) value : ℝ) <
            1 / (n + 1 : ℝ) :=
    exists_finite_completeType_forces_close_to_compact_pointTypeRealizations
      hsaturated hinfinite A sort point hsmall hcompact (by positivity)
  let fragment (n : ℕ) : Finset Condition := Classical.choose (hexists n)
  have hfragmentType (n : ℕ) : ∀ condition ∈ fragment n,
      condition ∈ TuplePartialType.completeType M.toPrestructure
        (liftedSubsetParameter M A)
        (M.toPrestructure.singletonAssignment sort point) :=
    (Classical.choose_spec (hexists n)).1
  have hfragmentForces (n : ℕ) : ∀ value : M.Carrier sort,
      (∀ condition ∈ fragment n,
        condition.SatisfiedBy M.toPrestructure
          (liftedSubsetParameter M A)
          (M.toPrestructure.singletonAssignment sort value)) →
      (normalizedSetDistance M.toPrestructure sort
        (pointTypeRealizations M A sort point) value : ℝ) <
          1 / (n + 1 : ℝ) :=
    (Classical.choose_spec (hexists n)).2
  let FragmentMember (n : ℕ) := { condition // condition ∈ fragment n }
  let enumeration (n : ℕ) :
      Fin (Fintype.card (FragmentMember n)) ≃ FragmentMember n :=
    (Fintype.equivFin (FragmentMember n)).symm
  let conditions (n : ℕ) (i : Fin (Fintype.card (FragmentMember n))) :
      ParameterizedFormulaCondition L (fun parameterSort ↦ A parameterSort)
        (Context.singleton sort) :=
    (enumeration n i).1.reindexParameters (fun _ name ↦ name.down)
  let predicates (n : ℕ) : StructureDefinablePredicate L
      (fun parameterSort ↦ A parameterSort) (Context.singleton sort)
      M.toPrestructure (fun _ name ↦ name.1) :=
    StructureDefinablePredicate.ofFiniteConditions (conditions n)
  refine ⟨StructureDefinablePredicate.countableSup predicates, ?_⟩
  ext tuple
  change tuple 0 ∈ pointTypeRealizations M A sort point ↔
    StructureDefinablePredicate.countableSup predicates tuple = trueValue
  rw [StructureDefinablePredicate.countableSup_eq_trueValue_iff]
  constructor
  · intro htype n
    rw [StructureDefinablePredicate.ofFiniteConditions_eq_trueValue_iff]
    intro i
    rw [ParameterizedFormulaCondition.satisfiedBy_reindexParameters]
    have hsame := tuplesHaveSameTypeOver_iff.mp htype
    have htarget := (hsame (enumeration n i).1).mp
      (hfragmentType n (enumeration n i).1 (enumeration n i).2)
    have htupleEq : tuple =
        M.toPrestructure.singletonAssignment sort (tuple 0) := by
      funext j
      fin_cases j
      rfl
    rw [htupleEq]
    exact htarget
  · intro hall
    let realizationSet := pointTypeRealizations M A sort point
    have hnonempty : realizationSet.Nonempty := by
      refine ⟨point, ?_⟩
      change TuplesHaveSameTypeOver M A (Context.singleton sort)
        (M.toPrestructure.singletonAssignment sort point)
        (M.toPrestructure.singletonAssignment sort point)
      rfl
    have hclosed : IsClosed realizationSet :=
      isClosed_pointTypeRealizations M A sort point
    have htupleEq : tuple =
        M.toPrestructure.singletonAssignment sort (tuple 0) := by
      funext i
      fin_cases i
      rfl
    have hclose (n : ℕ) :
        (normalizedSetDistance M.toPrestructure sort realizationSet
          (tuple 0) : ℝ) < 1 / (n + 1 : ℝ) := by
      apply hfragmentForces n (tuple 0)
      intro condition hcondition
      let member : FragmentMember n := ⟨condition, hcondition⟩
      let i : Fin (Fintype.card (FragmentMember n)) :=
        (enumeration n).symm member
      have hi : enumeration n i = member :=
        (enumeration n).apply_symm_apply member
      have hsatisfied :=
        (StructureDefinablePredicate.ofFiniteConditions_eq_trueValue_iff
          (conditions n) tuple).mp (hall n) i
      have horiginal :=
        (ParameterizedFormulaCondition.satisfiedBy_reindexParameters
          (enumeration n i).1 (fun _ name ↦ name.down)
          M.toPrestructure (fun _ name ↦ name.1) tuple).mp hsatisfied
      have hconditionEq : (enumeration n i).1 = condition :=
        congrArg Subtype.val hi
      rw [hconditionEq] at horiginal
      rw [← htupleEq]
      exact horiginal
    apply (normalizedSetDistance_eq_trueValue_iff_mem M.toPrestructure sort
      hnonempty hclosed (tuple 0)).mp
    apply Subtype.ext
    apply le_antisymm
    · by_contra hpositive
      have hpositive' : 0 <
          (normalizedSetDistance M.toPrestructure sort realizationSet
            (tuple 0) : ℝ) := lt_of_not_ge hpositive
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpositive'
      exact (not_lt_of_ge hn.le) (hclose n)
    · exact (normalizedSetDistance M.toPrestructure sort realizationSet
        (tuple 0)).2.1

/-- The converse direction of BBHU Exercise 10.8 for complete one-type
realization sets. -/
theorem mem_algebraicClosure_of_isCompact_pointTypeRealizations
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (halephOne : ℵ₁ ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hcompact : IsCompact (pointTypeRealizations M A sort point)) :
    point ∈ algebraicClosure M A sort := by
  have hinfinite : Cardinal.aleph0 ≤ kappa :=
    Cardinal.aleph0_lt_aleph_one.le.trans halephOne
  have hzero := isZeroSetOver_pointTypeRealizations_of_isCompact
    hsaturated hinfinite A sort point hsmall hcompact
  have hdefinable := hzero.isDefinableSetOver_of_isCompact
    (hsaturated.mono halephOne) hcompact
  refine ⟨pointTypeRealizations M A sort point, hcompact, ?_, hdefinable⟩
  change TuplesHaveSameTypeOver M A (Context.singleton sort)
    (M.toPrestructure.singletonAssignment sort point)
    (M.toPrestructure.singletonAssignment sort point)
  rfl

/-- In a saturated strongly homogeneous structure, algebraicity over a small
base is equivalent to compactness of the complete one-type realization set.
-/
theorem mem_algebraicClosure_iff_isCompact_pointTypeRealizations
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    point ∈ algebraicClosure M A sort ↔
      IsCompact (pointTypeRealizations M A sort point) := by
  constructor
  · exact isCompact_pointTypeRealizations_of_mem_algebraicClosure
      hhomogeneous (Cardinal.aleph0_lt_aleph_one.le.trans halephOne)
        A hsmall
  · exact mem_algebraicClosure_of_isCompact_pointTypeRealizations
      hsaturated halephOne A hsmall

/-- BBHU Exercise 10.8 in automorphism-orbit form. -/
theorem mem_algebraicClosure_iff_isCompact_automorphismOrbit
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    point ∈ algebraicClosure M A sort ↔
      IsCompact (automorphismOrbit M A sort point) := by
  rw [automorphismOrbit_eq_pointTypeRealizations hhomogeneous
    (Cardinal.aleph0_lt_aleph_one.le.trans halephOne)
      A sort point hsmall]
  exact mem_algebraicClosure_iff_isCompact_pointTypeRealizations
    hsaturated hhomogeneous halephOne A hsmall

namespace UniversalDomain

/-- BBHU Exercise 10.8 for an explicit universal domain. -/
theorem mem_algebraicClosure_iff_isCompact_automorphismOrbit
    {L : Signature.{u, v, w}} {theory : Theory L}
    {kappa : Cardinal.{max u v w x}}
    (U : UniversalDomain.{u, v, w, x} L theory kappa)
    (halephOne : ℵ₁ ≤ kappa)
    (A : ∀ sort, Set (U.model.Carrier sort)) {sort : L.SortType}
    {point : U.model.Carrier sort}
    (hsmall : U.Small (LiftedSubsetNames U.model A)) :
    point ∈ algebraicClosure U.model A sort ↔
      IsCompact (automorphismOrbit U.model A sort point) :=
  ContinuousLogic.mem_algebraicClosure_iff_isCompact_automorphismOrbit
    U.saturated U.stronglyHomogeneous halephOne A hsmall

end UniversalDomain

end

end ContinuousLogic
