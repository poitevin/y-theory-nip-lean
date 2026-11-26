import ContinuousLogic.Types.DefinableSetElementaryExtension

/-!
# Algebraic-closure laws

This module develops the closure calculus from BBHU Section 10.  Its first
slice proves that definability, definable closure, and algebraic closure do not
change when a parameter family is replaced by a sortwise dense subfamily.

The proof is formula-level and assumption-free: uniform continuity moves the
finitely many parameters in each approximating formula into the dense
subfamily, and a two-error estimate recovers the original definable predicate.
In particular, no saturation, homogeneity, or algebraic-closure transitivity
theorem is used.
-/

namespace ContinuousLogic

noncomputable section

open Set

universe u v w x

/-- Every named parameter is algebraic over the parameter family.  This is
BBHU Proposition 10.11(1), exposed directly at the `acl` API. -/
theorem subset_algebraicClosure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    A sort ⊆ algebraicClosure M A sort :=
  (subset_definableClosure M A sort).trans
    (definableClosure_subset_algebraicClosure M A sort)

/-- The subtype inclusion from `A` to `B` has dense interpreted image when
`A ⊆ B ⊆ closure A`, sort by sort. -/
theorem parameterImageDense_subtype_of_dense_subset
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ B sort)
    (hdense : ∀ sort, B sort ⊆ closure (A sort)) :
    ParameterImageDense
      (fun sort (name : A sort) ↦
        (⟨name.1, hAB sort name.2⟩ : B sort))
      M.toPrestructure (fun _ (name : B _) ↦ name.1) := by
  intro sort name ε hε
  obtain ⟨point, hpointA, hpoint⟩ :=
    Metric.mem_closure_iff.mp (hdense sort name.2) ε hε
  exact ⟨⟨point, hpointA⟩, by simpa [dist_comm] using hpoint⟩

namespace IsDefinablePredicateOver

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L}
  {A B : ∀ sort, Set (M.Carrier sort)}
  {arity : ℕ} {domain : Context L arity}
  {predicate : M.toPrestructure.Assignment domain → TruthValue}

/-- A predicate definable over a parameter family is already definable over
any sortwise dense subfamily. -/
theorem of_dense_subset
    (hAB : ∀ sort, A sort ⊆ B sort)
    (hdense : ∀ sort, B sort ⊆ closure (A sort))
    (hpredicate : IsDefinablePredicateOver M.toPrestructure B domain predicate) :
    IsDefinablePredicateOver M.toPrestructure A domain predicate := by
  let map : ∀ sort, A sort → B sort :=
    fun sort name ↦ ⟨name.1, hAB sort name.2⟩
  have hparameterDense : ParameterImageDense map M.toPrestructure
      (fun _ (name : B _) ↦ name.1) :=
    parameterImageDense_subtype_of_dense_subset hAB hdense
  obtain ⟨definable, hdefinable⟩ := hpredicate
  refine ⟨{
    toFun := predicate
    exists_formula_uniformly_close := ?_ }, rfl⟩
  intro ε hε
  obtain ⟨formulaB, hformulaB⟩ :=
    definable.exists_formula_uniformly_close (half_pos hε)
  obtain ⟨formulaA, hformulaA⟩ :=
    formulaB.exists_denseParameterApproximation hparameterDense (half_pos hε)
  refine ⟨formulaA, fun tuple ↦ ?_⟩
  have htarget : definable tuple = predicate tuple :=
    congrFun hdefinable tuple
  calc
    dist (formulaA.value M.toPrestructure
        (fun _ (name : A _) ↦ name.1) tuple) (predicate tuple) ≤
      dist (formulaA.value M.toPrestructure
          (fun _ (name : A _) ↦ name.1) tuple)
          (formulaB.value M.toPrestructure
            (fun _ (name : B _) ↦ name.1) tuple) +
        dist (formulaB.value M.toPrestructure
          (fun _ (name : B _) ↦ name.1) tuple) (predicate tuple) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      gcongr
      · exact hformulaA tuple
      · rw [← htarget]
        exact hformulaB tuple
    _ = ε := by ring

/-- Definability is unchanged after passing from a parameter family to a
sortwise dense subfamily. -/
theorem iff_of_dense_subset
    (hAB : ∀ sort, A sort ⊆ B sort)
    (hdense : ∀ sort, B sort ⊆ closure (A sort)) :
    IsDefinablePredicateOver M.toPrestructure A domain predicate ↔
      IsDefinablePredicateOver M.toPrestructure B domain predicate := by
  constructor
  · exact mono hAB
  · exact of_dense_subset hAB hdense

end IsDefinablePredicateOver

/-- A set is definable over a parameter family exactly when it is definable
over a sortwise dense subfamily. -/
theorem isDefinableSetOver_iff_of_dense_subset
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ B sort)
    (hdense : ∀ sort, B sort ⊆ closure (A sort))
    {sort : L.SortType} (set : Set (M.Carrier sort)) :
    IsDefinableSetOver M A set ↔ IsDefinableSetOver M B set :=
  IsDefinablePredicateOver.iff_of_dense_subset hAB hdense

/-- Definable closure is unchanged when the parameter base is replaced by a
sortwise dense superfamily.  This is BBHU Exercise 10.10(4). -/
theorem definableClosure_eq_of_dense_subset
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ B sort)
    (hdense : ∀ sort, B sort ⊆ closure (A sort))
    (sort : L.SortType) :
    definableClosure M A sort = definableClosure M B sort := by
  ext point
  exact IsDefinablePredicateOver.iff_of_dense_subset hAB hdense

/-- Algebraic closure is unchanged when the parameter base is replaced by a
sortwise dense superfamily.  This is BBHU Proposition 10.11(4). -/
theorem algebraicClosure_eq_of_dense_subset
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    {A B : ∀ sort, Set (M.Carrier sort)}
    (hAB : ∀ sort, A sort ⊆ B sort)
    (hdense : ∀ sort, B sort ⊆ closure (A sort))
    (sort : L.SortType) :
    algebraicClosure M A sort = algebraicClosure M B sort := by
  ext point
  constructor
  · intro hpoint
    exact algebraicClosure_mono M hAB sort hpoint
  · rintro ⟨set, hcompact, hpoint, hdefinable⟩
    exact ⟨set, hcompact, hpoint,
      (isDefinableSetOver_iff_of_dense_subset hAB hdense set).mpr hdefinable⟩

/-- Closing every parameter sort does not change definable closure. -/
@[simp]
theorem definableClosure_closure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    definableClosure M (fun parameterSort ↦ closure (A parameterSort)) sort =
      definableClosure M A sort := by
  symm
  exact definableClosure_eq_of_dense_subset M
    (fun parameterSort ↦ subset_closure) (fun _ ↦ Set.Subset.rfl) sort

/-- Closing every parameter sort does not change algebraic closure. -/
@[simp]
theorem algebraicClosure_closure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType) :
    algebraicClosure M (fun parameterSort ↦ closure (A parameterSort)) sort =
      algebraicClosure M A sort := by
  symm
  exact algebraicClosure_eq_of_dense_subset M
    (fun parameterSort ↦ subset_closure) (fun _ ↦ Set.Subset.rfl) sort

end

end ContinuousLogic
