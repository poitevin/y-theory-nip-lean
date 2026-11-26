import YTheoryNIP.HilbertCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! The basis-cardinality argument for absorbing an isometrically embedded Hilbert space. -/

namespace YTheoryNIP.HilbertCoordinates

open scoped RealInnerProductSpace
open Cardinal

noncomputable section

theorem synthesize_unit {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : I → H} (hv : Orthonormal ℝ v) (i : I) :
    synthesize hv (unit i) = v i := by
  classical
  rw [synthesize, unit, OrthogonalFamily.linearIsometry_apply_single]
  simp

def l2Basis (I : Type*) : HilbertBasis I ℝ (L2 I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (L2 I))

theorem l2Basis_apply {I : Type*} (i : I) : l2Basis I i = unit i := rfl

def reindexL2 {I J : Type*} (e : I ≃ J) : L2 I ≃ₗᵢ[ℝ] L2 J :=
  LinearIsometryEquiv.ofSurjective (includeL2 e.toEmbedding) (by
    let f := includeL2 e.toEmbedding
    let W := LinearMap.range f.toLinearMap
    have hu (j : J) : unit j ∈ W := by
      refine ⟨unit (e.symm j), ?_⟩
      change synthesize ((unit_orthonormal J).comp e.toEmbedding e.injective) _ = _
      rw [synthesize_unit]
      change unit (e (e.symm j)) = _
      rw [e.apply_symm_apply]
    have hW : IsClosed (W : Set (L2 J)) :=
      f.isometry.isUniformInducing.isComplete_range.isClosed
    have hle : Submodule.span ℝ (Set.range (unit (I := J))) ≤ W :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
    have htop := Submodule.topologicalClosure_minimal _ hle hW
    have hd : (Submodule.span ℝ (Set.range (unit (I := J)))).topologicalClosure = ⊤ := by
      convert (l2Basis J).dense_span using 2
    rw [hd] at htop
    exact fun x => htop (show x ∈ (⊤ : Submodule ℝ (L2 J)) from Submodule.mem_top))

theorem reindexL2_apply {I J : Type*} (e : I ≃ J) (x : L2 I) (i : I) :
    reindexL2 e x (e i) = x i := by
  have h : reindexL2 e (unit i) = unit (e i) :=
    synthesize_unit ((unit_orthonormal J).comp e.toEmbedding e.injective) i
  rw [← inner_unit (reindexL2 e x), ← h, LinearIsometryEquiv.inner_map_map, inner_unit]

def productBasis (I J : Type*) : HilbertBasis (I ⊕ J) ℝ (Coordinates I J) :=
  HilbertBasis.mk (coordinates_orthonormal I J) (span_coordinates I J).ge

theorem productBasis_row (I J : Type*) (x : Coordinates I J) (i : I) :
    (productBasis I J).repr x (.inl i) = x.fst i := by
  rw [HilbertBasis.repr_apply_apply]
  have h := HilbertBasis.coe_mk (coordinates_orthonormal I J) (span_coordinates I J).ge
  change (productBasis I J : I ⊕ J → Coordinates I J) = _ at h
  rw [h]
  exact (real_inner_comm x (row i)).trans (inner_row x i)

theorem productBasis_col (I J : Type*) (x : Coordinates I J) (j : J) :
    (productBasis I J).repr x (.inr j) = x.snd j := by
  rw [HilbertBasis.repr_apply_apply]
  have h := HilbertBasis.coe_mk (coordinates_orthonormal I J) (span_coordinates I J).ge
  change (productBasis I J : I ⊕ J → Coordinates I J) = _ at h
  rw [h]
  exact (real_inner_comm x (col j)).trans (inner_col x j)

section SeparableEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem orthonormal_countable [TopologicalSpace.SeparableSpace H] {I : Type*}
    {v : I → H} (hv : Orthonormal ℝ v) : Countable I := by
  classical
  let B (i : I) := Metric.ball (v i) (1 / 2)
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j h
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hdist : 1 ≤ dist (v i) (v j) := by
      rw [dist_eq_norm]
      have hi := hv.norm_eq_one i
      have hj := hv.norm_eq_one j
      have hij := hv.2 h
      have hsq := norm_sub_sq_real (v i) (v j)
      rw [hi, hj, hij] at hsq
      nlinarith [norm_nonneg (v i - v j)]
    have hxi := Metric.mem_ball.mp hx
    have hxj := Metric.mem_ball.mp hy
    linarith [dist_triangle_left (v i) (v j) x]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

/-- Separability is required on this Hilbert space itself. -/
def separableIsometry [TopologicalSpace.SeparableSpace H] : H →ₗᵢ[ℝ] L2 ℕ := by
  let s := Classical.choose (exists_hilbertBasis ℝ H)
  let b := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℝ H))
  letI : Countable s := orthonormal_countable b.orthonormal
  let emb := Classical.choose (exists_injective_nat s)
  exact (includeL2 ⟨emb, Classical.choose_spec (exists_injective_nat s)⟩).comp b.repr.toLinearIsometry

end SeparableEmbedding

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- An infinite-dimensional Hilbert space absorbs a Hilbert space already embedded in it. -/
theorem exists_absorption (f : X →ₗᵢ[ℝ] H) (g : L2 ℕ →ₗᵢ[ℝ] H) :
    Nonempty (H ≃ₗᵢ[ℝ] WithLp 2 (H × X)) := by
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ X
  let v (i : s) := f (b i)
  have ho : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry f
  let er := Equiv.ofInjective v ho.linearIndependent.injective
  have hv : v ∘ er.symm = ((↑) : Set.range v → H) := by
    funext x
    exact congrArg Subtype.val (er.apply_symm_apply x)
  have hs : Orthonormal ℝ ((↑) : Set.range v → H) := hv ▸ ho.comp er.symm er.symm.injective
  obtain ⟨t, c, hst, _⟩ := hs.exists_hilbertBasis_extension
  let e : s ↪ t := ⟨fun i => ⟨v i, hst (Set.mem_range_self i)⟩,
    fun _ _ h => ho.linearIndependent.injective (congrArg Subtype.val h)⟩
  have ht : Infinite t := by
    by_contra! h
    letI := Fintype.ofFinite t
    letI : FiniteDimensional ℝ H := c.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    have hg := ((unit_orthonormal ℕ).comp_linearIsometry g).linearIndependent
    exact (not_lt_of_ge (aleph0_le_mk ℕ)) hg.lt_aleph0_of_finiteDimensional
  have hc : Cardinal.mk (t ⊕ s) = Cardinal.lift.{v} (Cardinal.mk t) := by
    rw [Cardinal.mk_sum]
    apply Cardinal.add_eq_left
    · simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.mpr (aleph0_le_mk t)
    · exact Cardinal.lift_mk_le_lift_mk_of_injective e.injective
  have hcard : Cardinal.lift.{max u v} (Cardinal.mk t) =
      Cardinal.lift.{u} (Cardinal.mk (t ⊕ s)) := by
    rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, v}, hc]
  let E := Classical.choice (Cardinal.lift_mk_eq'.mp hcard)
  exact ⟨c.repr.trans ((reindexL2 E).trans
    ((productBasis t s).repr.symm.trans (c.repr.symm.withLpProdCongr 2 b.repr.symm)))⟩

end
end YTheoryNIP.HilbertCoordinates
