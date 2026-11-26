import ContinuousLogic.Elementary.FiniteParameterWitness

/-!
# Partial elementary extensions and finite tuple types

This file begins the formalization of BBHU Definitions 7.11--7.13 and
Proposition 7.12.  Two interpretations of the same typed parameter names are
partial elementary when the corresponding constant expansions are
elementarily equivalent.  A finite family of conditions is transferred by
quantifying its maximum-violation formula in those expansions.  Saturation
then realizes the reciprocal-approximation closure of a complete finite-tuple
type, with exact satisfaction recovered analytically.

The transfinite construction of the elementary embedding and the subsequent
back-and-forth automorphism theorem are intentionally left to later modules;
neither is assumed here.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y z

open Cardinal

/-- Two interpretations of the same typed names have the same complete type
when their constant expansions are elementarily equivalent. -/
def ParameterInterpretationsElementarilyEquivalent
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort) : Prop :=
  ElementarilyEquivalent (M.withConstants source) (N.withConstants target)

/-- Two finite tuples have the same complete type over paired parameter
interpretations when they satisfy exactly the same parameterized rational
conditions. -/
def ParameterizedTuplesHaveSameType
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (sourceTuple : M.Assignment domain) (targetTuple : N.Assignment domain) :
    Prop :=
  ∀ condition : ParameterizedFormulaCondition L Parameters domain,
    condition.SatisfiedBy M source sourceTuple ↔
      condition.SatisfiedBy N target targetTuple

namespace ParameterizedFormulaCondition

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity conditionCount : ℕ} {domain : Context L arity}

/-- A finite family exactly realized over one parameter interpretation has a
simultaneous reciprocal-approximate realization over any elementarily
equivalent interpretation of the same names. -/
theorem exists_forall_reciprocalApproximation_satisfiedBy_of_parameterEquivalence
    (conditions : Fin conditionCount →
      ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hequivalent :
      ParameterInterpretationsElementarilyEquivalent M N source target)
    (sourceTuple : M.Assignment domain)
    (hsatisfied : ∀ i, (conditions i).SatisfiedBy M source sourceTuple)
    (level : Fin conditionCount → ℕ) :
    ∃ targetTuple : N.Assignment domain, ∀ i,
      ((conditions i).reciprocalApproximation (level i)).SatisfiedBy N
        target targetTuple := by
  let violation := finiteViolationFormula conditions
  have hsourceValue : violation.realize (M.withConstants source) sourceTuple =
      trueValue :=
    (finiteViolationFormula_realize_eq_trueValue_iff
      conditions M source sourceTuple).2 hsatisfied
  have hsourceInf : (Formula.iInfAll (L := L.withConstants Parameters)
      domain violation).sentenceValue
      (M.withConstants source) = trueValue := by
    apply le_antisymm
    · have hle := Formula.iInfAll_sentenceValue_le
        (L := L.withConstants Parameters) domain violation
        (M.withConstants source) sourceTuple
      simpa only [hsourceValue] using hle
    · exact bot_le
  have htargetInf : (Formula.iInfAll (L := L.withConstants Parameters)
      domain violation).sentenceValue
      (N.withConstants target) = trueValue := by
    rw [← hequivalent
      (Formula.iInfAll (L := L.withConstants Parameters) domain violation)]
    exact hsourceInf
  let maximumLevel : ℕ := Finset.univ.sup level
  let ε : ℝ := 1 / (maximumLevel + 1)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  obtain ⟨targetTuple, htargetTuple⟩ :=
    Formula.exists_realize_lt_iInfAll_add
      (L := L.withConstants Parameters) domain violation
      (N.withConstants target) ε hε
  have hmaximum : (violation.realize (N.withConstants target) targetTuple : ℝ) <
      ε := by
    rw [htargetInf, trueValue_coe, zero_add] at htargetTuple
    exact htargetTuple
  have hmaximum' :
      ((Connective.finiteSup conditionCount fun j ↦
        (conditions j).condition.violationFormula.realize N
          ((conditions j).assignment N target targetTuple) : TruthValue) : ℝ) <
        ε := by
    simpa only [violation, finiteViolationFormula, Formula.realize,
      realize_violationFormulaWithConstants] using hmaximum
  refine ⟨targetTuple, fun i ↦ ?_⟩
  have hviolation :
      (((conditions i).condition.violationFormula.realize N
        ((conditions i).assignment N target targetTuple)) : ℝ) < ε := by
    apply lt_of_le_of_lt ?_ hmaximum'
    change ((conditions i).condition.violationFormula.realize N
        ((conditions i).assignment N target targetTuple) : ℝ) ≤
      (Connective.finiteSup conditionCount fun j ↦
        (conditions j).condition.violationFormula.realize N
          ((conditions j).assignment N target targetTuple) : TruthValue)
    exact_mod_cast Finset.le_sup
      (f := fun j ↦
        (conditions j).condition.violationFormula.realize N
          ((conditions j).assignment N target targetTuple))
      (Finset.mem_univ i)
  have hlevel : level i ≤ maximumLevel := by
    exact Finset.le_sup (f := level) (Finset.mem_univ i)
  have hdenominator :
      ((level i : ℝ) + 1) ≤ (maximumLevel : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hlevel 1
  have hreciprocal :
      1 / ((maximumLevel : ℝ) + 1) ≤ 1 / ((level i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hdenominator
  have hbound := hviolation.trans_le hreciprocal
  change ((conditions i).condition.reciprocalApproximation (level i)).SatisfiedBy
    N ((conditions i).assignment N target targetTuple)
  simpa only [
    FormulaCondition.reciprocalApproximation, FormulaCondition.upperReciprocal,
    FormulaCondition.SatisfiedBy, FormulaCondition.reciprocalThreshold,
    Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, ε] using hbound.le

end ParameterizedFormulaCondition

namespace TuplePartialType

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- The complete parameterized type of one tuple in a prestructure. -/
def completeType (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    TuplePartialType L Parameters domain :=
  { condition | condition.SatisfiedBy M parameter tuple }

/-- Close a partial type under every reciprocal violation approximation. -/
def reciprocalApproximationClosure
    (partialType : TuplePartialType L Parameters domain) :
    TuplePartialType L Parameters domain :=
  { approximation | ∃ condition ∈ partialType, ∃ level,
      approximation = condition.reciprocalApproximation level }

/-- Realizing the reciprocal closure of a type forces exact realization of
the original type. -/
theorem realizedBy_of_realizedBy_reciprocalApproximationClosure
    {partialType : TuplePartialType L Parameters domain}
    {M : Prestructure.{u, v, w, x} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    {tuple : M.Assignment domain}
    (hrealized : (reciprocalApproximationClosure partialType).RealizedBy
      M parameter tuple) :
    partialType.RealizedBy M parameter tuple := by
  intro condition hcondition
  apply condition.satisfiedBy_of_forall_reciprocalApproximation
  intro level
  exact hrealized (condition.reciprocalApproximation level)
    ⟨condition, hcondition, level, rfl⟩

/-- The reciprocal closure of a realized complete type is finitely
satisfiable over any elementarily equivalent interpretation of its
parameters. -/
theorem reciprocalApproximationClosure_completeType_finitelySatisfiable
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hequivalent :
      ParameterInterpretationsElementarilyEquivalent M N source target)
    (sourceTuple : M.Assignment domain) :
    (reciprocalApproximationClosure
      (completeType M source sourceTuple)).FinitelySatisfiableIn N target := by
  classical
  intro fragment hfragment
  let IndexedCondition := { condition // condition ∈ fragment }
  let enumeration : Fin (Fintype.card IndexedCondition) ≃ IndexedCondition :=
    (Fintype.equivFin IndexedCondition).symm
  have hrepresentation (i : Fin (Fintype.card IndexedCondition)) :
      ∃ condition ∈ completeType M source sourceTuple, ∃ level,
        (enumeration i).1 = condition.reciprocalApproximation level :=
    hfragment (enumeration i).1 (enumeration i).2
  let condition (i : Fin (Fintype.card IndexedCondition)) :
      ParameterizedFormulaCondition L Parameters domain :=
    Classical.choose (hrepresentation i)
  have hcondition (i : Fin (Fintype.card IndexedCondition)) :
      condition i ∈ completeType M source sourceTuple :=
    (Classical.choose_spec (hrepresentation i)).1
  let level (i : Fin (Fintype.card IndexedCondition)) : ℕ :=
    Classical.choose (Classical.choose_spec (hrepresentation i)).2
  have henumeration (i : Fin (Fintype.card IndexedCondition)) :
      (enumeration i).1 = (condition i).reciprocalApproximation (level i) :=
    Classical.choose_spec (Classical.choose_spec (hrepresentation i)).2
  obtain ⟨targetTuple, htargetTuple⟩ :=
    ParameterizedFormulaCondition.exists_forall_reciprocalApproximation_satisfiedBy_of_parameterEquivalence
      condition source target hequivalent sourceTuple hcondition level
  refine ⟨targetTuple, ?_⟩
  intro approximation hmem
  let index : Fin (Fintype.card IndexedCondition) :=
    enumeration.symm ⟨approximation, hmem⟩
  have hindexed : enumeration index = ⟨approximation, hmem⟩ :=
    enumeration.apply_symm_apply ⟨approximation, hmem⟩
  have happroximation : approximation =
      (condition index).reciprocalApproximation (level index) := by
    have hvalue : (enumeration index).1 = approximation :=
      congrArg Subtype.val hindexed
    exact hvalue.symm.trans (henumeration index)
  rw [happroximation]
  exact htargetTuple index

end TuplePartialType

namespace ParameterizedTuplesHaveSameType

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- One-way preservation of every rational condition already gives equality
of complete parameterized types. -/
theorem of_satisfiedBy_imp
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ sort, Parameters sort → M.Carrier sort}
    {target : ∀ sort, Parameters sort → N.Carrier sort}
    {sourceTuple : M.Assignment domain} {targetTuple : N.Assignment domain}
    (hforward : ∀ condition :
      ParameterizedFormulaCondition L Parameters domain,
      condition.SatisfiedBy M source sourceTuple →
        condition.SatisfiedBy N target targetTuple) :
    ParameterizedTuplesHaveSameType M N source target sourceTuple targetTuple := by
  intro condition
  constructor
  · exact hforward condition
  · intro htarget
    cases hshape : condition.condition with
    | upper formula threshold =>
        simp only [ParameterizedFormulaCondition.SatisfiedBy,
          FormulaCondition.SatisfiedBy, hshape] at htarget ⊢
        by_contra hsource
        have hlt :
            (formula.realize N (condition.assignment N target targetTuple) : ℝ) <
              (formula.realize M
                (condition.assignment M source sourceTuple) : ℝ) :=
          lt_of_le_of_lt htarget (lt_of_not_ge hsource)
        obtain ⟨q, hnq, hqm⟩ := exists_rat_btwn hlt
        let separatorThreshold : RationalTruthValue :=
          ⟨q, by
            constructor
            · exact_mod_cast
                (lt_of_le_of_lt
                  (formula.realize N
                    (condition.assignment N target targetTuple)).property.1
                  hnq).le
            · exact_mod_cast
                (lt_of_lt_of_le hqm
                  (formula.realize M
                    (condition.assignment M source sourceTuple)).property.2).le⟩
        let separator : ParameterizedFormulaCondition L Parameters domain :=
          { condition with condition := .lower formula separatorThreshold }
        have hseparatorSource :
            separator.SatisfiedBy M source sourceTuple := by
          exact hqm.le
        have hseparatorTarget := hforward separator hseparatorSource
        exact (not_le_of_gt hnq) hseparatorTarget
    | lower formula threshold =>
        simp only [ParameterizedFormulaCondition.SatisfiedBy,
          FormulaCondition.SatisfiedBy, hshape] at htarget ⊢
        by_contra hsource
        have hlt :
            (formula.realize M
              (condition.assignment M source sourceTuple) : ℝ) <
              (formula.realize N
                (condition.assignment N target targetTuple) : ℝ) :=
          lt_of_lt_of_le (lt_of_not_ge hsource) htarget
        obtain ⟨q, hmq, hqn⟩ := exists_rat_btwn hlt
        let separatorThreshold : RationalTruthValue :=
          ⟨q, by
            constructor
            · exact_mod_cast
                (lt_of_le_of_lt
                  (formula.realize M
                    (condition.assignment M source sourceTuple)).property.1
                  hmq).le
            · exact_mod_cast
                (lt_of_lt_of_le hqn
                  (formula.realize N
                    (condition.assignment N target targetTuple)).property.2).le⟩
        let separator : ParameterizedFormulaCondition L Parameters domain :=
          { condition with condition := .upper formula separatorThreshold }
        have hseparatorSource :
            separator.SatisfiedBy M source sourceTuple := by
          exact hmq.le
        have hseparatorTarget := hforward separator hseparatorSource
        exact (not_le_of_gt hqn) hseparatorTarget

end ParameterizedTuplesHaveSameType

/-- BBHU's finite-tuple extension step: saturation realizes the complete type
of any finite source tuple over a small pair of elementarily equivalent
parameter interpretations. -/
theorem IsSaturated.exists_parameterizedTuple_sameType
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {kappa : Cardinal.{max u v w y}}
    {Parameters : L.SortType → Type (max u v w y)}
    (hsaturated : IsSaturated N kappa)
    (source : ∀ sort, Parameters sort → M.Carrier sort)
    (target : ∀ sort, Parameters sort → N.Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < kappa)
    (hequivalent :
      ParameterInterpretationsElementarilyEquivalent M N source target)
    {arity : ℕ} {domain : Context L arity}
    (sourceTuple : M.Assignment domain) :
    ∃ targetTuple : N.Assignment domain,
      ParameterizedTuplesHaveSameType M N source target
        sourceTuple targetTuple := by
  let completeType := TuplePartialType.completeType M source sourceTuple
  let approximationType :=
    TuplePartialType.reciprocalApproximationClosure completeType
  have hfinite : approximationType.FinitelySatisfiableIn N target := by
    exact TuplePartialType.reciprocalApproximationClosure_completeType_finitelySatisfiable
      source target hequivalent sourceTuple
  obtain ⟨targetTuple, htargetTuple⟩ :=
    hsaturated Parameters target hcard arity domain approximationType hfinite
  refine ⟨targetTuple, ParameterizedTuplesHaveSameType.of_satisfiedBy_imp ?_⟩
  intro condition hcondition
  have hcomplete : condition ∈ completeType := hcondition
  exact TuplePartialType.realizedBy_of_realizedBy_reciprocalApproximationClosure
    htargetTuple condition hcomplete

end

end ContinuousLogic
