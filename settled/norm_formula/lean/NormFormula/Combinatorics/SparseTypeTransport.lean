import NormFormula.Combinatorics.SparseOrderType

/-! Pairwise order transport for the truncated-gap codes. -/

namespace NormFormula.HalfGraph

@[simp]
theorem natOrderRelation_eq_lt_iff (i j : ℕ) :
    natOrderRelation i j = .lt ↔ i < j := by
  by_cases hij : i < j
  · simp [natOrderRelation, hij]
  · by_cases hieq : i = j
    · simp [natOrderRelation, hieq]
    · simp [natOrderRelation, hij, hieq]

@[simp]
theorem natOrderRelation_eq_eq_iff (i j : ℕ) :
    natOrderRelation i j = .eq ↔ i = j := by
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    simp [natOrderRelation, hij, hne]
  · by_cases hieq : i = j
    · simp [natOrderRelation, hieq]
    · simp [natOrderRelation, hij, hieq]

/-- Equality of order-relation codes preserves strict order. -/
theorem natOrderRelation_eq_preserves_lt {i j i' j' : ℕ}
    (h : natOrderRelation i j = natOrderRelation i' j') :
    (i < j ↔ i' < j') := by
  rw [← natOrderRelation_eq_lt_iff i j,
    ← natOrderRelation_eq_lt_iff i' j', h]

/-- Equality of order-relation codes preserves equality. -/
theorem natOrderRelation_eq_preserves_eq {i j i' j' : ℕ}
    (h : natOrderRelation i j = natOrderRelation i' j') :
    (i = j ↔ i' = j') := by
  rw [← natOrderRelation_eq_eq_iff i j,
    ← natOrderRelation_eq_eq_iff i' j', h]

/-- Equal sparse types preserve strict order between any two labels. -/
theorem sparseOrderType_eq_preserves_pair_lt {D : Finset ℕ} {ℓ : ℕ}
    {copy copy' : Fin ℓ → CoordinateCopy} {index index' : Fin ℓ → ℕ}
    (h : sparseOrderType D copy index = sparseOrderType D copy' index')
    (a b : Fin ℓ) :
    (index a < index b ↔ index' a < index' b) := by
  exact natOrderRelation_eq_preserves_lt
    (sparseOrderType_eq_preserves_pair_relation h a b)

/-- Equal sparse types preserve equality between any two labels. -/
theorem sparseOrderType_eq_preserves_pair_eq {D : Finset ℕ} {ℓ : ℕ}
    {copy copy' : Fin ℓ → CoordinateCopy} {index index' : Fin ℓ → ℕ}
    (h : sparseOrderType D copy index = sparseOrderType D copy' index')
    (a b : Fin ℓ) :
    (index a = index b ↔ index' a = index' b) := by
  exact natOrderRelation_eq_preserves_eq
    (sparseOrderType_eq_preserves_pair_relation h a b)

end NormFormula.HalfGraph
