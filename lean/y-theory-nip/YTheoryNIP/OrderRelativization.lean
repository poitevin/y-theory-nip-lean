import YTheoryNIP.GraphIndices
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Tactic.FinCases

/-! Relativizing strict-order formulas to the parameter-free first row. -/

namespace YTheoryNIP.OrderRelativization

open FirstOrder CellGraph
open scoped FirstOrder

private abbrev G := CellGraph.language

/-- The order language has one binary relation, interpreted as strict order. -/
abbrev orderLanguage := CellGraph.language

/-- The interpretation domain in any ambient graph. -/
def Row (A : Type*) [G.Structure A] := {p : A // thetaFirstRow.Realize ![p]}

instance orderStructure (A : Type*) [G.Structure A] : orderLanguage.Structure (Row A) where
  funMap f := nomatch f
  RelMap
    | .parallel, a => thetaEarlier.Realize ![(a 0).val, (a 1).val]

instance natOrderStructure : orderLanguage.Structure ℕ where
  funMap f := nomatch f
  RelMap
    | .parallel, a => a 0 < a 1

private def varOf {α : Type*} : G.Term α → α
  | .var a => a
  | .func f _ => nomatch f

private theorem term_eq_var {α : Type*} (t : G.Term α) : t = .var (varOf t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact nomatch f

private def atVariables {α β : Type*} {n : ℕ} (φ : G.Formula α)
    (g : α → β ⊕ Fin n) : G.BoundedFormula β n :=
  Language.BoundedFormula.relabel g φ

private theorem realize_atVariables {A α β : Type*} [G.Structure A] {n : ℕ}
    (φ : G.Formula α) (g : α → β ⊕ Fin n) (v : β → A) (xs : Fin n → A) :
    (atVariables φ g).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [atVariables, Language.BoundedFormula.realize_relabel, Language.Formula.Realize,
    Fin.castAdd_zero,
    Subsingleton.elim (xs ∘ Fin.natAdd n : Fin 0 → A) default]
  rfl

/-- Replace the order atom with the first-row order formula and restrict
every quantifier to the first-row formula. -/
def relativize {α : Type*} {n : ℕ} : orderLanguage.BoundedFormula α n → G.BoundedFormula α n
  | .falsum => .falsum
  | .equal x y => .equal x y
  | .rel .parallel a => atVariables thetaEarlier (varOf ∘ a)
  | .imp p q => .imp (relativize p) (relativize q)
  | @Language.BoundedFormula.all _ _ n p =>
    ((atVariables thetaFirstRow (fun _ => .inr (Fin.last n))).imp (relativize p)).all

private theorem val_comp_snoc {A : Type*} [G.Structure A] {n : ℕ}
    (x : Row A) (xs : Fin n → Row A) :
    Subtype.val ∘ Fin.snoc xs x = Fin.snoc (Subtype.val ∘ xs) x.val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Function.comp_def]
  · simp [Function.comp_def]

/-- Satisfaction of the restricted graph formula is satisfaction of the
original order formula on the interpreted row. -/
theorem relativize_realize {A α : Type*} [G.Structure A] {n : ℕ}
    (φ : orderLanguage.BoundedFormula α n) (v : α → Row A) (xs : Fin n → Row A) :
    (relativize φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t u =>
    rw [term_eq_var t, term_eq_var u]
    change Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs) (varOf t) =
      Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs) (varOf u) ↔
      Sum.elim v xs (varOf t) = Sum.elim v xs (varOf u)
    have h : Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs) =
        Subtype.val ∘ Sum.elim v xs := by
      funext i
      cases i <;> rfl
    rw [h]
    exact Subtype.ext_iff.symm
  | rel r a =>
    cases r
    rw [relativize, realize_atVariables]
    have h : Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ xs) =
        Subtype.val ∘ Sum.elim v xs := by
      funext i
      cases i <;> rfl
    rw [h]
    change thetaEarlier.Realize (Subtype.val ∘ Sum.elim v xs ∘ varOf ∘ a) ↔ _
    have he : (Subtype.val ∘ Sum.elim v xs ∘ varOf ∘ a) =
        ![((a 0).realize (Sum.elim v xs)).val, ((a 1).realize (Sum.elim v xs)).val] := by
      funext i
      have hv (t : G.Term _) : t.realize (Sum.elim v xs) = Sum.elim v xs (varOf t) := by
        cases t with
        | var _ => rfl
        | func f _ => exact nomatch f
      fin_cases i <;> simp [Function.comp_def, hv] <;> rfl
    rw [he]
    rfl
  | imp p q hp hq =>
    rw [relativize, Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_imp,
      hp xs, hq xs]
  | all p hp =>
    rw [relativize, Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_all]
    have hguard (x : A) :
        (atVariables thetaFirstRow (fun _ => .inr (Fin.last _))).Realize
          (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) x) ↔ thetaFirstRow.Realize ![x] := by
      rw [realize_atVariables]
      have he : Sum.elim (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) x) ∘
          (fun _ : Fin 1 => Sum.inr (Fin.last _)) = ![x] := by
        funext i
        fin_cases i
        simp [Function.comp_def]
      rw [he]
    constructor
    · intro h x
      apply (hp (Fin.snoc xs x)).mp
      have he := congrArg ((relativize p).Realize (Subtype.val ∘ v)) (val_comp_snoc x xs)
      exact he.mpr ((Language.BoundedFormula.realize_imp.mp (h x.val))
        ((hguard x.val).mpr x.property))
    · intro h x
      rw [Language.BoundedFormula.realize_imp]
      intro hx
      let a : Row A := ⟨x, (hguard x).mp hx⟩
      have ha := (hp (Fin.snoc xs a)).mpr (h a)
      have he := congrArg ((relativize p).Realize (Subtype.val ∘ v)) (val_comp_snoc a xs)
      exact he.mp ha

theorem relativize_formula_realize {A α : Type*} [G.Structure A]
    (φ : orderLanguage.Formula α) (v : α → Row A) :
    Language.Formula.Realize (relativize φ) (Subtype.val ∘ v) ↔ φ.Realize v := by
  have h := relativize_realize φ v default
  rw [show Subtype.val ∘ (default : Fin 0 → Row A) = (default : Fin 0 → A)
    from Subsingleton.elim _ _] at h
  exact h

theorem relativize_sentence_realize {A : Type*} [G.Structure A]
    (φ : orderLanguage.Sentence) : A ⊨ relativize φ ↔ Row A ⊨ φ := by
  have h := relativize_formula_realize φ (default : Empty → Row A)
  have h' : Subtype.val ∘ (default : Empty → Row A) = (default : Empty → A) :=
    Subsingleton.elim _ _
  rw [h'] at h
  exact h

/-- An elementary map of ambient graphs induces an elementary map of their
interpreted rows. -/
def mapRow {A B : Type*} [G.Structure A] [G.Structure B] (f : A ↪ₑ[G] B) :
    Row A ↪ₑ[orderLanguage] Row B where
  toFun a := ⟨f a.val, by
    have h : f ∘ (![a.val] : Fin 1 → A) = ![f a.val] := by
      funext i
      fin_cases i
      rfl
    rw [← h]
    exact (f.map_formula thetaFirstRow ![a.val]).mpr a.property⟩
  map_formula' := by
    intro n φ v
    rw [← relativize_formula_realize, ← relativize_formula_realize]
    exact f.map_formula (relativize φ) (Subtype.val ∘ v)

end YTheoryNIP.OrderRelativization
