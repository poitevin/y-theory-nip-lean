import ContinuousLogic.Types.DefinablePredicates

/-!
# Countable zero sets

A countable family of definable predicates has a single definable predicate
with exactly their common zero locus.  The construction is the decaying
supremum `sup n, p_n / (n + 1)`.  Its first `N` terms are definable by a finite
connective, and its remaining terms are uniformly at most `1 / (N + 1)`.

This is the reusable infinite-connective fragment needed for the internal
proof of the compact-zero-set theorem surrounding BBHU Proposition 10.6.
-/

namespace ContinuousLogic

/-- The decreasing positive truth-value weight `1 / (n + 1)`. -/
noncomputable def TruthValue.reciprocalWeight (n : ℕ) : TruthValue :=
  ⟨1 / (n + 1 : ℝ), by
    constructor
    · positivity
    · exact (div_le_one (by positivity)).2 (by norm_num)⟩

@[simp]
theorem TruthValue.coe_reciprocalWeight (n : ℕ) :
    (reciprocalWeight n : ℝ) = 1 / (n + 1 : ℝ) :=
  rfl

theorem TruthValue.reciprocalWeight_pos (n : ℕ) :
    0 < (reciprocalWeight n : ℝ) := by
  simp only [coe_reciprocalWeight]
  positivity

namespace StructureDefinablePredicate

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- The decaying supremum that codes the simultaneous zero set of a countable
family of definable predicates. -/
noncomputable def countableSup
    (predicates : ℕ → StructureDefinablePredicate L Parameters domain M parameter) :
    StructureDefinablePredicate L Parameters domain M parameter where
  toFun := fun tuple ↦
    ⨆ n, TruthValue.product (TruthValue.reciprocalWeight n) (predicates n tuple)
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    let approximant := finiteSup (fun i : Fin N ↦
        mulLeft (TruthValue.reciprocalWeight i) (predicates i))
    obtain ⟨formula, hformula⟩ :=
      approximant.exists_formula_uniformly_close (half_pos hε)
    refine ⟨formula, fun tuple ↦ ?_⟩
    calc
      dist (formula.value M parameter tuple)
          (⨆ n, TruthValue.product (TruthValue.reciprocalWeight n)
            (predicates n tuple)) ≤
          dist (formula.value M parameter tuple) (approximant tuple) +
            dist (approximant tuple)
              (⨆ n, TruthValue.product (TruthValue.reciprocalWeight n)
                (predicates n tuple)) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        gcongr
        · exact hformula tuple
        · change dist
            (Finset.univ.sup fun i : Fin N ↦
              TruthValue.product (TruthValue.reciprocalWeight i) (predicates i tuple))
            (⨆ n, TruthValue.product (TruthValue.reciprocalWeight n)
              (predicates n tuple)) < ε / 2
          let finiteValue : TruthValue := Finset.univ.sup fun i : Fin N ↦
            TruthValue.product (TruthValue.reciprocalWeight i) (predicates i tuple)
          let allValue : TruthValue := ⨆ n,
            TruthValue.product (TruthValue.reciprocalWeight n) (predicates n tuple)
          have hfinite_le : finiteValue ≤ allValue := by
            apply Finset.sup_le
            intro i _
            exact le_iSup (fun n ↦
              TruthValue.product (TruthValue.reciprocalWeight n)
                (predicates n tuple)) i
          have hall_le : (allValue : ℝ) ≤
              (finiteValue : ℝ) + 1 / (N + 1 : ℝ) := by
            change (↑(⨆ n, TruthValue.product
                (TruthValue.reciprocalWeight n) (predicates n tuple)) : ℝ) ≤ _
            rw [Set.Icc.coe_iSup zero_le_one]
            apply ciSup_le
            intro n
            by_cases hn : n < N
            · let i : Fin N := ⟨n, hn⟩
              have hterm : TruthValue.product (TruthValue.reciprocalWeight n)
                    (predicates n tuple) ≤ finiteValue := by
                exact Finset.le_sup (f := fun i : Fin N ↦
                  TruthValue.product (TruthValue.reciprocalWeight i)
                    (predicates i tuple)) (Finset.mem_univ i)
              exact (show (TruthValue.product (TruthValue.reciprocalWeight n)
                  (predicates n tuple) : ℝ) ≤ (finiteValue : ℝ) from hterm).trans
                (le_add_of_nonneg_right (by positivity))
            · have hNn : N ≤ n := Nat.le_of_not_gt hn
              calc
                (TruthValue.product (TruthValue.reciprocalWeight n)
                    (predicates n tuple) : ℝ) =
                    (1 / (n + 1 : ℝ)) * (predicates n tuple : ℝ) := by
                      simp
                _ ≤ 1 / (n + 1 : ℝ) := by
                  exact mul_le_of_le_one_right (by positivity) (predicates n tuple).2.2
                _ ≤ 1 / (N + 1 : ℝ) := by
                  apply one_div_le_one_div_of_le (by positivity)
                  exact_mod_cast Nat.add_le_add_right hNn 1
                _ ≤ (finiteValue : ℝ) + 1 / (N + 1 : ℝ) := by
                  exact le_add_of_nonneg_left finiteValue.2.1
          change |(finiteValue : ℝ) - (allValue : ℝ)| < ε / 2
          have hfinite_le_real : (finiteValue : ℝ) ≤ (allValue : ℝ) :=
            hfinite_le
          rw [abs_of_nonpos (sub_nonpos.mpr hfinite_le_real)]
          have hdiff : (allValue : ℝ) - (finiteValue : ℝ) ≤
              1 / (N + 1 : ℝ) :=
            sub_le_iff_le_add.mpr (by simpa [add_comm] using hall_le)
          simpa only [neg_sub] using hdiff.trans_lt hN
      _ = ε := by ring

@[simp]
theorem countableSup_apply
    (predicates : ℕ → StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    countableSup predicates tuple =
      ⨆ n, TruthValue.product (TruthValue.reciprocalWeight n) (predicates n tuple) :=
  rfl

theorem countableSup_eq_trueValue_iff
    (predicates : ℕ → StructureDefinablePredicate L Parameters domain M parameter)
    (tuple : M.Assignment domain) :
    countableSup predicates tuple = trueValue ↔
      ∀ n, predicates n tuple = trueValue := by
  rw [countableSup_apply]
  constructor
  · intro hall n
    apply (TruthValue.product_eq_trueValue_iff
      (TruthValue.reciprocalWeight_pos n)).mp
    apply le_antisymm
    · rw [← hall]
      exact le_iSup (fun i ↦ TruthValue.product
        (TruthValue.reciprocalWeight i) (predicates i tuple)) n
    · exact bot_le
  · intro hall
    apply le_antisymm
    · apply iSup_le
      intro n
      rw [hall n]
      have hproduct : TruthValue.product (TruthValue.reciprocalWeight n)
          trueValue = trueValue :=
        (TruthValue.product_eq_trueValue_iff
          (TruthValue.reciprocalWeight_pos n)).mpr rfl
      rw [hproduct]
    · exact bot_le

end StructureDefinablePredicate

/-- A tuple set is a zero set over `A` when it is the zero locus of one
predicate definable over the many-sorted parameter set `A`. -/
def IsZeroSetOver {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (set : Set (M.Assignment domain)) : Prop :=
  ∃ predicate : StructureDefinablePredicate L (fun sort ↦ A sort) domain M
      (fun _ name ↦ name.1),
    set = {tuple | predicate tuple = trueValue}

namespace IsZeroSetOver

/-- Every definable zero set is metrically closed. -/
theorem isClosed {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {A : ∀ sort, Set (M.Carrier sort)}
    {arity : ℕ} {domain : Context L arity}
    {set : Set (M.Assignment domain)}
    (hset : IsZeroSetOver M A domain set) : IsClosed set := by
  obtain ⟨predicate, rfl⟩ := hset
  exact isClosed_singleton.preimage predicate.uniformContinuous.continuous

end IsZeroSetOver

/-- Countable intersections of zero sets over the same parameter family are
again zero sets over that family. -/
theorem isZeroSetOver_iInter {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (A : ∀ sort, Set (M.Carrier sort))
    {arity : ℕ} (domain : Context L arity)
    (sets : ℕ → Set (M.Assignment domain))
    (hsets : ∀ n, IsZeroSetOver M A domain (sets n)) :
    IsZeroSetOver M A domain (⋂ n, sets n) := by
  choose predicates hpredicates using hsets
  refine ⟨StructureDefinablePredicate.countableSup predicates, ?_⟩
  ext tuple
  simp only [Set.mem_iInter, Set.mem_setOf_eq,
    StructureDefinablePredicate.countableSup_eq_trueValue_iff]
  constructor
  · intro h n
    have : tuple ∈ sets n := h n
    rw [hpredicates n] at this
    exact this
  · intro h n
    rw [hpredicates n]
    exact h n

end ContinuousLogic
