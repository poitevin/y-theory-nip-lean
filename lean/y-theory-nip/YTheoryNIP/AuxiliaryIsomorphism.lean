import YTheoryNIP.AuxiliaryBanachEmbedding

/-! Compatible Hilbert and order maps induce auxiliary structure isomorphisms. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples

open scoped NNReal Classical

noncomputable section

universe u

variable {I J H K : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def isoSort (σ : I ≃o J) (W : H ≃ₗᵢ[ℝ] K) :
    (r : AuxSort) → Carrier I H r → Carrier J K r
  | none, i => σ i
  | some _, x => ⟨W x.val, W.norm_map x.val ▸ x.property⟩

/-- The Hilbert-and-order relabeling is an isomorphism of the actual
auxiliary language. -/
def structureIso (A : Axes I H) (B : Axes J K)
    (σ : I ≃o J) (W : H ≃ₗᵢ[ℝ] K)
    (hE : ∀ i, W (A.E i).val = (B.E (σ i)).val)
    (hF : ∀ i, W (A.F i).val = (B.F (σ i)).val) :
    Isomorphism (standard A).toPrestructure (standard B).toPrestructure where
  toFun := isoSort σ W
  isometry := by
    intro r
    cases r with
    | none =>
      apply Isometry.of_dist_eq
      intro x y
      rw [standard_index_dist B, standard_index_dist A]
      simp only [isoSort]
      have hσ : σ (x : I) = σ (y : I) ↔ (x : I) = (y : I) := σ.injective.eq_iff
      split_ifs <;> tauto
    | some r =>
      exact Isometry.of_dist_eq fun x y => W.isometry.dist_eq x.val y.val
  map_function := by
    intro n Γ r s a
    cases s with
    | hilbert s =>
      apply Subtype.ext
      cases s with
      | inclusion _ => rfl
      | zero _ => exact W.map_zero
      | neg _ => exact W.map_neg _
      | add _ _ => exact W.map_add _ _
      | smul c _ => exact W.map_smul (c : ℝ) _
    | row => exact Subtype.ext (hE (a 0))
    | col => exact Subtype.ext (hF (a 0))
  map_predicate := by
    intro n Γ p a
    cases p
    rw [standard_lt A,standard_lt B]
    simp only [isoSort,σ.lt_iff_lt]
    split_ifs <;> rfl
  bijective := by
    intro r
    cases r with
    | none => exact σ.bijective
    | some r =>
      constructor
      · intro x y h
        exact Subtype.ext (W.injective (congrArg Subtype.val h))
      · intro y
        refine ⟨⟨W.symm y.val,(W.symm.norm_map _).trans_le y.property⟩,?_⟩
        exact Subtype.ext (W.apply_symm_apply _)

@[simp] theorem structureIso_val (A : Axes I H) (B : Axes J K)
    (σ : I ≃o J) (W : H ≃ₗᵢ[ℝ] K)
    (hE : ∀ i, W (A.E i).val = (B.E (σ i)).val)
    (hF : ∀ i, W (A.F i).val = (B.F (σ i)).val)
    (r : ℚ≥0) (x : RationalNormBall H r) :
    (structureIso A B σ W hE hF (some r) x : RationalNormBall K r).val = W x.val := rfl

end
end YTheoryNIP.AuxiliaryLanguage
