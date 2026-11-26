import Mathlib.ModelTheory.Semantics

/-! The language and formulas of the cell graph in Lemma 3.3. -/

namespace YTheoryNIP
namespace CellGraph

open FirstOrder Language

/-- A triangular cell with its row strictly below its column in the index order. -/
@[ext] structure Cell (I : Type*) [LT I] where
  row : I
  col : I
  row_lt_col : row < col

/-- Incidence includes equality, since a cell shares both indices with itself. -/
def Parallel {I : Type*} [LT I] (e f : Cell I) : Prop :=
  e.row = f.row ∨ e.col = f.col

theorem parallel_refl {I : Type*} [LT I] (e : Cell I) : Parallel e e :=
  Or.inl rfl

/-- The only relation symbol has arity two. -/
inductive Relation : ℕ → Type
  | parallel : Relation 2

/-- The language of the cell graph, with logical equality. -/
def language : Language where
  Functions _ := Empty
  Relations := Relation

instance cellStructure {I : Type*} [LT I] : language.Structure (Cell I) where
  funMap f := nomatch f
  RelMap
    | .parallel, xs => Parallel (xs 0) (xs 1)

section Syntax

variable {α : Type*} {n : ℕ}

private abbrev Var (α : Type*) (n : ℕ) := α ⊕ Fin n

-- A new binder appends its variable to the in-scope bound variables.
private def liftVar (x : Var α n) : Var α (n + 1) :=
  Sum.map id Fin.castSucc x

private def bound : Var α (n + 1) :=
  Sum.inr (Fin.last n)

private def parallelAt (x y : Var α n) : language.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := language) Relation.parallel (.var x) (.var y)

private def equalAt (x y : Var α n) : language.BoundedFormula α n :=
  Term.bdEqual (.var x) (.var y)

private def cornerAt (o : Var α n) : language.BoundedFormula α n :=
  let o' := liftVar (liftVar o)
  let u := liftVar bound
  let v := bound
  (((parallelAt u o' ⊓ parallelAt v o').imp (parallelAt u v)).all).all

private def firstRowAt (p : Var α n) : language.BoundedFormula α n :=
  (cornerAt bound ⊓ parallelAt (liftVar p) bound).ex

private def columnBelowAt (p g : Var α n) : language.BoundedFormula α n :=
  (firstRowAt g).not ⊓ parallelAt g p

private def earlierAt (p q : Var α n) : language.BoundedFormula α n :=
  firstRowAt p ⊓ (firstRowAt q ⊓ ((equalAt p q).not ⊓
    ((columnBelowAt (liftVar p) bound).imp
      (columnBelowAt (liftVar (liftVar q)) bound ⊓ parallelAt (liftVar bound) bound).ex).all))

private def columnParameterAt (e p : Var α n) : language.BoundedFormula α n :=
  firstRowAt p ⊓ parallelAt e p

private def accessibleAt (e p : Var α n) : language.BoundedFormula α n :=
  firstRowAt p ⊓
    ((firstRowAt bound).not ⊓ (parallelAt bound (liftVar e) ⊓ parallelAt bound (liftVar p))).ex

private def leastAccessibleAt (e p : Var α n) : language.BoundedFormula α n :=
  accessibleAt e p ⊓
    ((accessibleAt (liftVar e) bound).imp (earlierAt bound (liftVar p)).not).all

/-- The corner formula `θ₀(o)`. -/
def thetaCorner : language.Formula (Fin 1) :=
  cornerAt (.inl 0)

/-- The first-row formula `θ_P(p)`. -/
def thetaFirstRow : language.Formula (Fin 1) :=
  firstRowAt (.inl 0)

/-- Membership `g ∈ C(p)`, with free variables in the order `p, g`. -/
def columnBelow : language.Formula (Fin 2) :=
  columnBelowAt (.inl 0) (.inl 1)

/-- The first-row strict-order formula `θ_≺(p,q)`. -/
def thetaEarlier : language.Formula (Fin 2) :=
  earlierAt (.inl 0) (.inl 1)

/-- The formula `p ∈ P ∧ e ∥ p`, with free variables `e, p`. -/
def columnParameter : language.Formula (Fin 2) :=
  columnParameterAt (.inl 0) (.inl 1)

/-- Membership `p ∈ A(e)`, with free variables `e, p`. -/
def accessible : language.Formula (Fin 2) :=
  accessibleAt (.inl 0) (.inl 1)

/-- The formula `p = min_≺ A(e)`, with free variables `e, p`. -/
def leastAccessible : language.Formula (Fin 2) :=
  leastAccessibleAt (.inl 0) (.inl 1)

/-- The two recovery conditions for an off-row cell, with free variables
`e, p, q` (the cell, its column parameter, and its least accessible parameter). -/
def recovers : language.Formula (Fin 3) :=
  (firstRowAt (.inl 0)).not ⊓
    (columnParameterAt (.inl 0) (.inl 1) ⊓ leastAccessibleAt (.inl 0) (.inl 2))

/-- The matrix of the existential formula in Step 1 of Theorem 3.9.
The column argument is already a first-row parameter in that application. -/
def recoveryWitness : language.Formula (Fin 3) :=
  (firstRowAt (.inl 0)).not ⊓
    (parallelAt (.inl 0) (.inl 1) ⊓ leastAccessibleAt (.inl 0) (.inl 2))

end Syntax

section Semantics

variable {I α : Type*} [LT I] {n : ℕ} {v : α → Cell I} {xs : Fin n → Cell I}

@[local simp] private theorem eval_liftVar (x : Var α n) (a : Cell I) :
    Sum.elim v (Fin.snoc xs a) (liftVar x) = Sum.elim v xs x := by
  cases x <;> simp [liftVar]

@[local simp] private theorem eval_bound (a : Cell I) :
    Sum.elim v (Fin.snoc xs a) bound = a := by
  simp [bound]

@[local simp] private theorem realize_parallelAt (x y : Var α n) :
    (parallelAt x y).Realize v xs ↔ Parallel (Sum.elim v xs x) (Sum.elim v xs y) := by
  rw [parallelAt, BoundedFormula.realize_rel₂]
  rfl

private theorem realize_cornerAt (o : Var α n) :
    (cornerAt o).Realize v xs ↔
      ∀ u w, Parallel u (Sum.elim v xs o) ∧ Parallel w (Sum.elim v xs o) → Parallel u w := by
  simp [cornerAt]

private theorem realize_firstRowAt (p : Var α n) :
    (firstRowAt p).Realize v xs ↔
      ∃ o, (∀ u w, Parallel u o ∧ Parallel w o → Parallel u w) ∧
        Parallel (Sum.elim v xs p) o := by
  simp [firstRowAt, realize_cornerAt]

/-- Semantics of the corner formula, before using any order hypotheses. -/
theorem realize_thetaCorner_iff_neighborhood (o : Cell I) :
    thetaCorner.Realize ![o] ↔
      ∀ u w, Parallel u o ∧ Parallel w o → Parallel u w := by
  simp [thetaCorner, Formula.Realize, realize_cornerAt]

/-- The first row consists of the neighbors of a cell satisfying the corner formula. -/
theorem realize_thetaFirstRow_iff_exists_corner (p : Cell I) :
    thetaFirstRow.Realize ![p] ↔ ∃ o, thetaCorner.Realize ![o] ∧ Parallel p o := by
  simp only [realize_thetaCorner_iff_neighborhood]
  simp [thetaFirstRow, Formula.Realize, realize_firstRowAt]

-- At any binder depth, evaluating the first-row formula uses just the value of its argument.
@[local simp] private theorem realize_firstRowAt_on (p : Var α n) :
    (firstRowAt p).Realize v xs ↔ thetaFirstRow.Realize ![Sum.elim v xs p] := by
  rw [realize_firstRowAt, realize_thetaFirstRow_iff_exists_corner]
  simp only [realize_thetaCorner_iff_neighborhood]

@[local simp] private theorem realize_columnBelowAt (p g : Var α n) :
    (columnBelowAt p g).Realize v xs ↔
      ¬ thetaFirstRow.Realize ![Sum.elim v xs g] ∧
        Parallel (Sum.elim v xs g) (Sum.elim v xs p) := by
  simp [columnBelowAt]

/-- Semantics of the restriction `g ∈ C(p)` in the order formula. -/
theorem realize_columnBelow_iff_incidence (p g : Cell I) :
    columnBelow.Realize ![p, g] ↔ ¬ thetaFirstRow.Realize ![g] ∧ Parallel g p := by
  simp [columnBelow, Formula.Realize]

private theorem realize_earlierAt (p q : Var α n) :
    (earlierAt p q).Realize v xs ↔
      let a := Sum.elim v xs p
      let b := Sum.elim v xs q
      thetaFirstRow.Realize ![a] ∧ thetaFirstRow.Realize ![b] ∧ a ≠ b ∧
        ∀ g, columnBelow.Realize ![a, g] →
          ∃ g', columnBelow.Realize ![b, g'] ∧ Parallel g g' := by
  simp [earlierAt, equalAt, realize_columnBelow_iff_incidence]

/-- Semantics of the restricted universal and existential quantifiers in `θ_≺`. -/
theorem realize_thetaEarlier_iff_columns (p q : Cell I) :
    thetaEarlier.Realize ![p, q] ↔
      thetaFirstRow.Realize ![p] ∧ thetaFirstRow.Realize ![q] ∧ p ≠ q ∧
        ∀ g, columnBelow.Realize ![p, g] →
          ∃ g', columnBelow.Realize ![q, g'] ∧ Parallel g g' := by
  simp [thetaEarlier, Formula.Realize, realize_earlierAt]

@[local simp] private theorem realize_columnParameterAt (e p : Var α n) :
    (columnParameterAt e p).Realize v xs ↔
      thetaFirstRow.Realize ![Sum.elim v xs p] ∧ Parallel (Sum.elim v xs e) (Sum.elim v xs p) := by
  simp [columnParameterAt]

/-- Semantics of the column-parameter formula. -/
theorem realize_columnParameter_iff_incidence (e p : Cell I) :
    columnParameter.Realize ![e, p] ↔ thetaFirstRow.Realize ![p] ∧ Parallel e p := by
  simp [columnParameter, Formula.Realize]

@[local simp] private theorem realize_accessibleAt (e p : Var α n) :
    (accessibleAt e p).Realize v xs ↔
      thetaFirstRow.Realize ![Sum.elim v xs p] ∧
        ∃ g, ¬ thetaFirstRow.Realize ![g] ∧
          Parallel g (Sum.elim v xs e) ∧ Parallel g (Sum.elim v xs p) := by
  simp [accessibleAt]

/-- Semantics of membership in `A(e)`. -/
theorem realize_accessible_iff_exists (e p : Cell I) :
    accessible.Realize ![e, p] ↔ thetaFirstRow.Realize ![p] ∧
      ∃ g, ¬ thetaFirstRow.Realize ![g] ∧ Parallel g e ∧ Parallel g p := by
  simp [accessible, Formula.Realize]

private theorem realize_leastAccessibleAt (e p : Var α n) :
    (leastAccessibleAt e p).Realize v xs ↔
      let a := Sum.elim v xs e
      let b := Sum.elim v xs p
      accessible.Realize ![a, b] ∧ ∀ q, accessible.Realize ![a, q] → ¬ thetaEarlier.Realize ![q, b] := by
  simp [leastAccessibleAt, realize_accessible_iff_exists, realize_earlierAt,
    realize_thetaEarlier_iff_columns]

/-- Semantics of the least accessible parameter, using the paper's universal restriction. -/
theorem realize_leastAccessible_iff_minimal (e p : Cell I) :
    leastAccessible.Realize ![e, p] ↔
      accessible.Realize ![e, p] ∧ ∀ q, accessible.Realize ![e, q] → ¬ thetaEarlier.Realize ![q, p] := by
  simp [leastAccessible, Formula.Realize, realize_leastAccessibleAt]

/-- The combined formula asserts both recovery conditions on an off-row cell. -/
theorem realize_recovers_iff_conditions (e p q : Cell I) :
    recovers.Realize ![e, p, q] ↔
      ¬ thetaFirstRow.Realize ![e] ∧ columnParameter.Realize ![e, p] ∧
        leastAccessible.Realize ![e, q] := by
  rw [realize_columnParameter_iff_incidence, realize_leastAccessible_iff_minimal]
  simp [recovers, Formula.Realize, realize_leastAccessibleAt]

theorem realize_recoveryWitness_iff_recovers (e p q : Cell I)
    (hp : thetaFirstRow.Realize ![p]) :
    recoveryWitness.Realize ![e, p, q] ↔ recovers.Realize ![e, p, q] := by
  change BoundedFormula.Realize thetaFirstRow ![p] default at hp
  simp [recoveryWitness, recovers, Formula.Realize, hp, realize_leastAccessibleAt]

end Semantics

end CellGraph
end YTheoryNIP
