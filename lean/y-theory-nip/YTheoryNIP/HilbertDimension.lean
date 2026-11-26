import YTheoryNIP.HilbertAbsorption

/-! Hilbert dimension and its classification of separable real Hilbert spaces. -/

namespace YTheoryNIP.HilbertDimension

open Cardinal HilbertCoordinates

noncomputable section

universe u v w

variable (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def indices := Classical.choose (exists_hilbertBasis ℝ H)

private def basis : HilbertBasis (indices H) ℝ H :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℝ H))

def dimension : Cardinal.{w} := Cardinal.mk (indices H)

omit [CompleteSpace H] in
private theorem finite_basis_card_lift {ι : Type u} {κ : Type v} (b : HilbertBasis ι ℝ H)
    (c : HilbertBasis κ ℝ H) [Finite ι] :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ) := by
  letI := Fintype.ofFinite ι
  letI : FiniteDimensional ℝ H := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  letI := Cardinal.lt_aleph0_iff_finite.mp c.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
  letI := Fintype.ofFinite κ
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast,
    ← Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis,
    ← Module.finrank_eq_card_basis c.toOrthonormalBasis.toBasis]

omit [CompleteSpace H] in
theorem basis_card_lift [TopologicalSpace.SeparableSpace H] {ι : Type u} {κ : Type v}
    (b : HilbertBasis ι ℝ H) (c : HilbertBasis κ ℝ H) :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ) := by
  cases finite_or_infinite ι with
  | inl _ => exact finite_basis_card_lift H b c
  | inr _ =>
    cases finite_or_infinite κ with
    | inl _ => exact (finite_basis_card_lift H c b).symm
    | inr _ =>
      letI := orthonormal_countable b.orthonormal
      letI := orthonormal_countable c.orthonormal
      rw [Cardinal.mk_eq_aleph0 ι, Cardinal.mk_eq_aleph0 κ, Cardinal.lift_aleph0, Cardinal.lift_aleph0]

omit [CompleteSpace H] in
theorem basis_card [TopologicalSpace.SeparableSpace H] {ι κ : Type u}
    (b : HilbertBasis ι ℝ H) (c : HilbertBasis κ ℝ H) :
    Cardinal.mk ι = Cardinal.mk κ := by
  simpa only [Cardinal.lift_id] using basis_card_lift H b c

/-- A separable Hilbert space has at most countably many Hilbert basis vectors. -/
theorem dimension_le_aleph0 [TopologicalSpace.SeparableSpace H] : dimension H ≤ ℵ₀ := by
  letI := orthonormal_countable (basis H).orthonormal
  exact Cardinal.mk_le_aleph0

variable {H} {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Hilbert dimension is invariant under isometries between independent carrier universes. -/
theorem lift_dimension_eq_of_iso [TopologicalSpace.SeparableSpace H] (e : H ≃ₗᵢ[ℝ] G) :
    Cardinal.lift.{v} (dimension H) = Cardinal.lift.{w} (dimension G) :=
  basis_card_lift H (basis H) (HilbertBasis.ofRepr (e.trans (basis G).repr))

theorem nonempty_iso_iff_lift [TopologicalSpace.SeparableSpace H] :
    Nonempty (H ≃ₗᵢ[ℝ] G) ↔ Cardinal.lift.{v} (dimension H) = Cardinal.lift.{w} (dimension G) := by
  constructor
  · rintro ⟨e⟩
    exact lift_dimension_eq_of_iso e
  · intro h
    let a := Classical.choice (Cardinal.lift_mk_eq'.mp h)
    exact ⟨(basis H).repr.trans ((reindexL2 a).trans (basis G).repr.symm)⟩

variable {G' : Type w} [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] [CompleteSpace G']

theorem dimension_eq_of_iso [TopologicalSpace.SeparableSpace H] (e : H ≃ₗᵢ[ℝ] G') :
    dimension H = dimension G' := by
  simpa only [Cardinal.lift_id] using lift_dimension_eq_of_iso e

theorem nonempty_iso_iff [TopologicalSpace.SeparableSpace H] :
    Nonempty (H ≃ₗᵢ[ℝ] G') ↔ dimension H = dimension G' := by
  simpa only [Cardinal.lift_id] using (nonempty_iso_iff_lift (H := H) (G := G'))

end
end YTheoryNIP.HilbertDimension
