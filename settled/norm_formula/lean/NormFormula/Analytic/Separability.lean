import NormFormula.Analytic.YSpace

/-! Separability of the renormed space `Y` by density of finite heads. -/

namespace NormFormula

noncomputable section

open Filter TopologicalSpace
open scoped Topology ENNReal

/-- A homeomorphic image of a separable space is separable. -/
private theorem separableSpace_of_homeomorph
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SeparableSpace A] (e : A ≃ₜ B) : SeparableSpace B := by
  have h : IsSeparable (Set.range e) := isSeparable_range e.continuous
  rw [e.surjective.range_eq] at h
  exact isSeparable_univ_iff.mp h

namespace HalfGraph

/-- Embed the first `k` real coordinates into `RealL2`. -/
def realL2HeadEmbed (k : ℕ) (v : Fin k → ℝ) : RealL2 :=
  ∑ i : Fin k, lp.single 2 (i : ℕ) (v i)

/-- The finite-head embedding into `RealL2` is continuous. -/
theorem continuous_realL2HeadEmbed (k : ℕ) :
    Continuous (realL2HeadEmbed k) := by
  apply continuous_finset_sum
  intro i hi
  exact (lp.isometry_single (E := fun _ : ℕ ↦ ℝ) (p := (2 : ENNReal))
    (i : ℕ)).continuous.comp (continuous_apply i)

/-- Restricting and re-embedding gives the standard finite head. -/
theorem realL2HeadEmbed_restrict (k : ℕ) (x : RealL2) :
    realL2HeadEmbed k (fun i ↦ x i) = (∑ i ∈ Finset.range k, lp.single 2 i (x i) : RealL2) := by
  simp only [realL2HeadEmbed, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

/-- The union of all finite-coordinate heads in `RealL2`. -/
def realL2FiniteHeadRange : Set RealL2 :=
  ⋃ k : ℕ, Set.range (realL2HeadEmbed k)

/-- Finite-coordinate vectors form a separable subset of `RealL2`. -/
theorem isSeparable_realL2FiniteHeadRange :
    IsSeparable realL2FiniteHeadRange := by
  exact IsSeparable.iUnion
    (fun k ↦ isSeparable_range (continuous_realL2HeadEmbed k))

/-- Finite-coordinate vectors are dense in `RealL2`. -/
theorem dense_realL2FiniteHeadRange :
    Dense realL2FiniteHeadRange := by
  rw [dense_iff_closure_eq]
  apply Set.Subset.antisymm
    (closure_minimal (Set.subset_univ _) isClosed_univ)
  intro x hx
  apply mem_closure_of_tendsto ((lp.hasSum_single (p := (2 : ENNReal)) (by norm_num) x).comp tendsto_finset_range)
  filter_upwards with k
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  exact ⟨fun i ↦ x i, realL2HeadEmbed_restrict k x⟩

/-- The real square-summable sequence space is separable. -/
noncomputable instance : SeparableSpace RealL2 :=
  dense_realL2FiniteHeadRange.isSeparable_iff.mp
    isSeparable_realL2FiniteHeadRange

/-- The Hilbert product underlying `Y` is separable. -/
noncomputable instance : SeparableSpace HilbertSpace :=
  separableSpace_of_homeomorph
    (WithLp.homeomorphProd 2 RealL2 RealL2).symm

/-- The renormed space `Y` is separable. -/
noncomputable instance : SeparableSpace Y :=
  separableSpace_of_homeomorph
    Y.continuousLinearEquivHilbert.symm.toHomeomorph

end HalfGraph

end

end NormFormula
