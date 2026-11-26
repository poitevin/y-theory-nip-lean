import YTheoryNIP.SignedQuotient
import Mathlib.Order.RelIso.Basic

/-! The order defined on the concrete quotient in Theorem 3.4. -/

namespace YTheoryNIP.ConcreteOrder

open CellGraph SignedQuotient

noncomputable section

/-- The subset defined by the parameter-free first-row formula. -/
def FirstRow := {p : SignClass // thetaFirstRow.Realize ![p]}

/-- The relation defined by the parameter-free first-row order formula. -/
def earlier (p q : FirstRow) : Prop := thetaEarlier.Realize ![p.val, q.val]

theorem firstRow_on_class (p : Cell ℕ) :
    thetaFirstRow.Realize ![classOf p] ↔ p.row = ⊥ := by
  have h : classOf ∘ (![p] : Fin 1 → Cell ℕ) = ![classOf p] := by
    funext i
    fin_cases i
    rfl
  rw [← h, realize_on_classes, realize_thetaFirstRow]

private theorem earlier_on_classes (p q : Cell ℕ) :
    thetaEarlier.Realize ![classOf p, classOf q] ↔
      p.row = ⊥ ∧ q.row = ⊥ ∧ p.col < q.col := by
  have h : classOf ∘ (![p, q] : Fin 2 → Cell ℕ) = ![classOf p, classOf q] := by
    funext i
    fin_cases i <;> rfl
  rw [← h, realize_on_classes, realize_thetaEarlier]

private def natToRow : ℕ ≃ {p : Cell ℕ // p.row = ⊥} where
  toFun n := ⟨firstRowCell (Nat.zero_lt_succ n), rfl⟩
  invFun p := p.val.col - 1
  left_inv n := by simp [firstRowCell]
  right_inv p := by
    apply Subtype.ext
    apply Cell.ext
    · exact p.property.symm
    · have h : 0 < p.val.col := bot_lt_of_lt p.val.row_lt_col
      change p.val.col - 1 + 1 = p.val.col
      omega

/-- The concrete first-row order is isomorphic to `(ℕ,<)` via
`n ↦ [e₀,ₙ₊₁]` in Lean's natural-number indexing. -/
def orderIso : RelIso (fun n m : ℕ => n < m) earlier where
  toEquiv := natToRow.trans (graphEquiv.toEquiv.subtypeEquiv (fun p => (firstRow_on_class p).symm))
  map_rel_iff' := by
    intro n m
    change thetaEarlier.Realize
      ![classOf (firstRowCell (Nat.zero_lt_succ n)),
        classOf (firstRowCell (Nat.zero_lt_succ m))] ↔ n < m
    rw [earlier_on_classes]
    simp [firstRowCell]

end
end YTheoryNIP.ConcreteOrder
