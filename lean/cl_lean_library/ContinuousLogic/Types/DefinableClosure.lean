import ContinuousLogic.Types.DefinableRepresentation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definable and algebraic closure

This module begins BBHU Section 10 without choosing a monster model.  A
many-sorted parameter subset is itself the family of legal parameter names,
so definability over an arbitrary set needs no enumeration or hidden choice.
It defines normalized distance to a set, definable elements and sets,
definable closure, and algebraic closure.  The first foundational laws include
parameter monotonicity, extensivity, `dcl ⊆ acl`, exact metric zero-set
characterizations, and metric closedness of definable closure.
-/

namespace ContinuousLogic

noncomputable section

open Set

universe u v w x z q

namespace Context

/-- The one-variable context in a specified sort. -/
def singleton {L : Signature.{u, v, w}} (sort : L.SortType) : Context L 1 :=
  fun _ ↦ sort

@[simp]
theorem singleton_zero {L : Signature.{u, v, w}} (sort : L.SortType) :
    singleton sort 0 = sort :=
  rfl

end Context

namespace Prestructure

/-- The assignment of one value to the one-variable context of its sort. -/
def singletonAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (value : M.Carrier sort) : M.Assignment (Context.singleton sort) :=
  fun _ ↦ value

@[simp]
theorem singletonAssignment_zero {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (value : M.Carrier sort) :
    M.singletonAssignment sort value 0 = value :=
  rfl

end Prestructure

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}

/-- The normalized distance from the sole object variable to a named
parameter of the same sort. -/
def pointDistanceParameter {sort : L.SortType} (name : Parameters sort) :
    ParameterizedFormula L Parameters (Context.singleton sort) where
  formulaArity := 2
  formulaDomain := fun _ ↦ sort
  source := fun i ↦ Fin.cases
    (.variable (.ofIndex 0))
    (fun j ↦ Fin.cases (.parameter name) Fin.elim0 j) i
  formula := .distance
    (.variable (.ofIndex 0))
    (.variable (.ofIndex 1))

@[simp]
theorem value_pointDistanceParameter {sort : L.SortType}
    (name : Parameters sort) (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment (Context.singleton sort)) :
    (pointDistanceParameter name).value M parameter tuple =
      normalizedDistance M sort (tuple 0) (parameter sort name) :=
  rfl

end ParameterizedFormula

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}}
  {SmallParameters : L.SortType → Type z}
  {LargeParameters : L.SortType → Type q}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, LargeParameters sort → M.Carrier sort}

/-- Enlarge or otherwise reindex the available parameter-name family. -/
def reindexParameters
    (map : ∀ sort, SmallParameters sort → LargeParameters sort)
    (predicate : StructureDefinablePredicate L SmallParameters domain M
      (fun sort name ↦ parameter sort (map sort name))) :
    StructureDefinablePredicate L LargeParameters domain M parameter where
  toFun := predicate.toFun
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨formula, hformula⟩ :=
      predicate.exists_formula_uniformly_close hε
    refine ⟨formula.reindexParameters map, fun tuple ↦ ?_⟩
    simpa using hformula tuple

@[simp]
theorem reindexParameters_toFun
    (map : ∀ sort, SmallParameters sort → LargeParameters sort)
    (predicate : StructureDefinablePredicate L SmallParameters domain M
      (fun sort name ↦ parameter sort (map sort name))) :
    (predicate.reindexParameters map : M.Assignment domain → TruthValue) =
      predicate :=
  rfl

end StructureDefinablePredicate

/-- A tuple predicate is definable over a many-sorted subset when it is a
uniform limit of formulas whose parameter names are elements of that subset.
-/
def IsDefinablePredicateOver {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (predicate : M.Assignment domain → TruthValue) : Prop :=
  ∃ definable : StructureDefinablePredicate L (fun sort ↦ A sort)
      domain M (fun _ name ↦ name.1),
    definable.toFun = predicate

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, x} L}
  {A B : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}
  {predicate : M.Assignment domain → TruthValue}

/-- Enlarging the allowed parameter set preserves definability. -/
theorem mono (hAB : ∀ sort, A sort ⊆ B sort)
    (hpredicate : IsDefinablePredicateOver M A domain predicate) :
    IsDefinablePredicateOver M B domain predicate := by
  obtain ⟨definable, hdefinable⟩ := hpredicate
  let map : ∀ sort, A sort → B sort :=
    fun sort name ↦ ⟨name.1, hAB sort name.2⟩
  refine ⟨definable.reindexParameters map, ?_⟩
  exact hdefinable

end IsDefinablePredicateOver

/-- Normalized metric distance to a set.  The empty set has the constantly
false distance predicate, as in the bounded continuous-logic convention. -/
def normalizedSetDistance {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (set : Set (M.Carrier sort)) (value : M.Carrier sort) : TruthValue := by
  by_cases hset : set.Nonempty
  · refine ⟨Metric.infDist value set / (L.metricBound sort : ℝ),
      div_nonneg Metric.infDist_nonneg (by positivity), ?_⟩
    apply (div_le_one (by exact_mod_cast L.metricBound_pos sort)).2
    obtain ⟨point, hpoint⟩ := hset
    exact (Metric.infDist_le_dist_of_mem hpoint).trans <| by
      exact_mod_cast M.diameter_le sort value point
  · exact falseValue

@[simp]
theorem normalizedSetDistance_empty {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (value : M.Carrier sort) :
    normalizedSetDistance M sort ∅ value = falseValue := by
  simp [normalizedSetDistance]

@[simp]
theorem normalizedSetDistance_singleton {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (point value : M.Carrier sort) :
    normalizedSetDistance M sort {point} value =
      normalizedDistance M sort value point := by
  apply Subtype.ext
  simp [normalizedSetDistance, Metric.infDist_singleton,
    normalizedDistance_coe, nndist_dist]

/-- For a nonempty set, normalized set distance vanishes exactly on its
metric closure. -/
theorem normalizedSetDistance_eq_trueValue_iff_mem_closure
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    {set : Set (M.Carrier sort)} (hset : set.Nonempty)
    (value : M.Carrier sort) :
    normalizedSetDistance M sort set value = trueValue ↔
      value ∈ closure set := by
  constructor
  · intro hzero
    have hreal := congrArg (fun result : TruthValue ↦ (result : ℝ)) hzero
    have hbound : (L.metricBound sort : ℝ) ≠ 0 := by
      exact_mod_cast L.metricBound_ne_zero sort
    have hinf : Metric.infDist value set = 0 := by
      simpa [normalizedSetDistance, hset, hbound] using hreal
    exact (Metric.mem_closure_iff_infDist_zero hset).2 hinf
  · intro hclosure
    apply Subtype.ext
    simp [normalizedSetDistance, hset,
      Metric.infDist_zero_of_mem_closure hclosure]

/-- For a nonempty closed set, normalized set distance vanishes exactly on
the set itself. -/
theorem normalizedSetDistance_eq_trueValue_iff_mem
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    {set : Set (M.Carrier sort)} (hset : set.Nonempty) (hclosed : IsClosed set)
    (value : M.Carrier sort) :
    normalizedSetDistance M sort set value = trueValue ↔ value ∈ set := by
  rw [normalizedSetDistance_eq_trueValue_iff_mem_closure M sort hset]
  rw [hclosed.closure_eq]

/-- Moving the second endpoint changes normalized distance by at most the
corresponding normalized displacement. -/
theorem dist_normalizedDistance_right_le {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (value first second : M.Carrier sort) :
    dist (normalizedDistance M sort value first)
        (normalizedDistance M sort value second) ≤
      dist first second / (L.metricBound sort : ℝ) := by
  change |dist value first / (L.metricBound sort : ℝ) -
      dist value second / (L.metricBound sort : ℝ)| ≤ _
  have hbound : 0 < (L.metricBound sort : ℝ) := by
    exact_mod_cast L.metricBound_pos sort
  rw [← sub_div]
  rw [abs_div]
  rw [abs_of_pos hbound]
  exact div_le_div_of_nonneg_right
    (by simpa only [Real.dist_eq] using
      dist_dist_dist_le_right value first second)
    hbound.le

/-- The normalized distance predicate to one point. -/
def pointDistancePredicate {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (point : M.Carrier sort) :
    M.Assignment (Context.singleton sort) → TruthValue :=
  fun tuple ↦ normalizedDistance M sort (tuple 0) point

/-- An element is definable over `A` when its singleton distance predicate is
definable over `A` (BBHU Definition 10.1). -/
def IsDefinableElementOver {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    (point : M.Carrier sort) : Prop :=
  IsDefinablePredicateOver M.toPrestructure A (Context.singleton sort)
    (pointDistancePredicate M.toPrestructure sort point)

/-- A set is definable over `A` when its normalized distance predicate is
definable over `A` (BBHU Definition 9.16). -/
def IsDefinableSetOver {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    (set : Set (M.Carrier sort)) : Prop :=
  IsDefinablePredicateOver M.toPrestructure A (Context.singleton sort)
    (fun tuple ↦ normalizedSetDistance M.toPrestructure sort set (tuple 0))

/-- Definable closure, sort by sort. -/
def definableClosure {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    Set (M.Carrier sort) :=
  {point | IsDefinableElementOver M A point}

/-- Algebraic closure, sort by sort. -/
def algebraicClosure {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    Set (M.Carrier sort) :=
  {point | ∃ set : Set (M.Carrier sort),
    IsCompact set ∧ point ∈ set ∧ IsDefinableSetOver M A set}

theorem mem_definableClosure_iff {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    {point : M.Carrier sort} :
    point ∈ definableClosure M A sort ↔ IsDefinableElementOver M A point :=
  Iff.rfl

theorem mem_algebraicClosure_iff {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)} {sort : L.SortType}
    {point : M.Carrier sort} :
    point ∈ algebraicClosure M A sort ↔
      ∃ set : Set (M.Carrier sort),
        IsCompact set ∧ point ∈ set ∧ IsDefinableSetOver M A set :=
  Iff.rfl

/-- A point's normalized distance predicate vanishes exactly at that point.
-/
theorem pointDistancePredicate_eq_trueValue_iff
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (sort : L.SortType) (point value : M.Carrier sort) :
    pointDistancePredicate M.toPrestructure sort point
        (M.toPrestructure.singletonAssignment sort value) = trueValue ↔
      value = point := by
  rw [show pointDistancePredicate M.toPrestructure sort point
      (M.toPrestructure.singletonAssignment sort value) =
      normalizedDistance M.toPrestructure sort value point from rfl]
  rw [show trueValue =
      normalizedDistance M.toPrestructure sort value value by
    apply Subtype.ext
    simp [normalizedDistance_coe]]
  rw [normalizedDistance_eq_iff_nndist_eq
    M.toPrestructure M.toPrestructure sort value point value value]
  simp only [nndist_self]
  exact ⟨M.eq_of_nndist_eq_zero, fun h ↦ by simp [h]⟩

/-- Every named parameter is definable over the parameter set. -/
theorem subset_definableClosure {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    A sort ⊆ definableClosure M A sort := by
  intro point hpoint
  let name : A sort := ⟨point, hpoint⟩
  refine ⟨StructureDefinablePredicate.ofFormula
      (M := M.toPrestructure)
      (parameter := fun sort (parameter : A sort) ↦ parameter.1)
      (ParameterizedFormula.pointDistanceParameter name), ?_⟩
  funext tuple
  exact ParameterizedFormula.value_pointDistanceParameter
    name M.toPrestructure
      (fun sort (parameter : A sort) ↦ parameter.1) tuple

/-- Definable closure is monotone in its parameter family. -/
theorem definableClosure_mono {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ B sort) (sort : L.SortType) :
    definableClosure M A sort ⊆ definableClosure M B sort := by
  intro point hpoint
  exact IsDefinablePredicateOver.mono hAB hpoint

/-- Algebraic closure is monotone in its parameter family. -/
theorem algebraicClosure_mono {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ B sort) (sort : L.SortType) :
    algebraicClosure M A sort ⊆ algebraicClosure M B sort := by
  rintro point ⟨set, hcompact, hpoint, hset⟩
  exact ⟨set, hcompact, hpoint, IsDefinablePredicateOver.mono hAB hset⟩

/-- Definable closure is contained in algebraic closure. -/
theorem definableClosure_subset_algebraicClosure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    definableClosure M A sort ⊆ algebraicClosure M A sort := by
  intro point hpoint
  obtain ⟨predicate, hpredicate⟩ := hpoint
  refine ⟨{point}, isCompact_singleton, mem_singleton point, ?_⟩
  refine ⟨predicate, ?_⟩
  rw [hpredicate]
  funext tuple
  exact (normalizedSetDistance_singleton M.toPrestructure sort point
    (tuple 0)).symm

/-- Definability of a point is closed under metric limits. -/
theorem isClosed_definableClosure {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    IsClosed (definableClosure M A sort) := by
  rw [← closure_subset_iff_isClosed]
  intro point hpoint
  refine ⟨{
    toFun := pointDistancePredicate M.toPrestructure sort point
    exists_formula_uniformly_close := ?_ }, rfl⟩
  intro ε hε
  have hbound : 0 < (L.metricBound sort : ℝ) := by
    exact_mod_cast L.metricBound_pos sort
  have hdelta : 0 < ε * (L.metricBound sort : ℝ) / 2 := by positivity
  obtain ⟨nearby, hnearby, hdistance⟩ :=
    Metric.mem_closure_iff.mp hpoint
      (ε * (L.metricBound sort : ℝ) / 2) hdelta
  obtain ⟨nearbyPredicate, hnearbyPredicate⟩ := hnearby
  obtain ⟨formula, hformula⟩ :=
    nearbyPredicate.exists_formula_uniformly_close (half_pos hε)
  refine ⟨formula, fun tuple ↦ ?_⟩
  have hnearbyValue : nearbyPredicate tuple =
      pointDistancePredicate M.toPrestructure sort nearby tuple := by
    exact congrFun hnearbyPredicate tuple
  calc
    dist (formula.value M.toPrestructure
        (fun _ parameter ↦ parameter.1) tuple)
        (pointDistancePredicate M.toPrestructure sort point tuple) ≤
      dist (formula.value M.toPrestructure
          (fun _ parameter ↦ parameter.1) tuple)
          (nearbyPredicate tuple) +
        dist (nearbyPredicate tuple)
          (pointDistancePredicate M.toPrestructure sort point tuple) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      gcongr
      · exact hformula tuple
      · rw [hnearbyValue]
        exact (dist_normalizedDistance_right_le M.toPrestructure sort
          (tuple 0) nearby point).trans_lt <| by
            rw [dist_comm] at hdistance
            apply (div_lt_iff₀ hbound).2
            linarith
    _ = ε := by ring

/-- Taking all elements as parameters gives the whole sort as definable
closure. -/
@[simp]
theorem definableClosure_univ {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) (sort : L.SortType) :
    definableClosure M (fun _ ↦ Set.univ :
      ∀ sort, Set (M.Carrier sort)) sort = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  exact subset_definableClosure M (fun _ ↦ Set.univ) sort

/-- Taking all elements as parameters gives the whole sort as algebraic
closure. -/
@[simp]
theorem algebraicClosure_univ {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) (sort : L.SortType) :
    algebraicClosure M (fun _ ↦ Set.univ :
      ∀ sort, Set (M.Carrier sort)) sort = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  exact (subset_definableClosure M (fun _ ↦ Set.univ) sort).trans
    (definableClosure_subset_algebraicClosure M
      (fun _ ↦ Set.univ) sort)

end
end ContinuousLogic
