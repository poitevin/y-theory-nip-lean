import ContinuousLogic.Theory

/-!
# Expansions by arbitrary families of constants

For every sort, an arbitrary type of names can be adjoined as new nullary
function symbols.  Prestructures expand by interpreting those names, and the
original language embeds syntactically into the expansion.  This is the
language layer used by partial types and diagrams.
-/

namespace ContinuousLogic

noncomputable section

open scoped NNReal

universe u v w x z

namespace Signature

/-- Function symbols after adjoining a sort-indexed family of names. -/
inductive ConstantExpansionFunction (L : Signature.{u, v, w})
    (Names : L.SortType → Type z) :
    {arity : ℕ} → (Fin arity → L.SortType) → L.SortType → Type (max u v z)
  | base {arity : ℕ} {domain : Fin arity → L.SortType} {codomain : L.SortType}
      (symbol : L.Function domain codomain) :
      ConstantExpansionFunction L Names domain codomain
  | named {sort} (name : Names sort) :
      ConstantExpansionFunction L Names (Fin.elim0 : Fin 0 → L.SortType) sort

/-- Adjoin arbitrary new constant symbols in every sort. -/
def withConstants (L : Signature.{u, v, w})
    (Names : L.SortType → Type z) : Signature.{u, max u v z, w} where
  SortType := L.SortType
  Function := ConstantExpansionFunction L Names
  Predicate := L.Predicate
  metricBound := L.metricBound
  metricBound_pos := L.metricBound_pos
  functionModulus
    | .base symbol => L.functionModulus symbol
    | .named _ => DistanceControl.zero
  predicateModulus := L.predicateModulus
  functionModulus_continuous
    | .base symbol => L.functionModulus_continuous symbol
    | .named _ => continuous_const
  predicateModulus_continuous := L.predicateModulus_continuous

end Signature

namespace Prestructure

/-- Expand a prestructure by an interpretation of the new constant names. -/
def withConstants {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort) :
    Prestructure.{u, max u v z, w, x} (L.withConstants Names) where
  Carrier := fun sort ↦ M.Carrier sort
  diameter_le := M.diameter_le
  functionInterpretation
    | .base symbol => M.functionInterpretation symbol
    | .named name => fun _ ↦ interpret _ name
  predicateInterpretation := M.predicateInterpretation
  function_control := by
    intro arity domain codomain symbol a b
    cases symbol with
    | base symbol => exact M.function_control symbol a b
    | named name => simp [Signature.withConstants]
  predicate_control := M.predicate_control

/-- Forget the newly adjoined constants. -/
def constantsReduct {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names)) :
    Prestructure.{u, v, w, x} L where
  Carrier := fun sort ↦ N.Carrier sort
  diameter_le := N.diameter_le
  functionInterpretation := fun symbol ↦
    N.functionInterpretation (.base symbol)
  predicateInterpretation := N.predicateInterpretation
  function_control := fun symbol ↦ N.function_control (.base symbol)
  predicate_control := N.predicate_control

/-- The value assigned to one named constant in an expanded prestructure. -/
def namedConstantValue {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names))
    {sort : L.SortType} (name : Names sort) : N.Carrier sort :=
  N.functionInterpretation (.named name) (fun i ↦ Fin.elim0 i)

end Prestructure

namespace Structure

/-- Expand a separated structure by interpretations of new constants. -/
def withConstants {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L)
    {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort) :
    Structure.{u, max u v z, w, x} (L.withConstants Names) where
  toPrestructure := M.toPrestructure.withConstants interpret
  eq_of_nndist_eq_zero := M.eq_of_nndist_eq_zero

/-- Forget constants from a separated expanded structure. -/
def constantsReduct {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z}
    (N : Structure.{u, max u v z, w, x} (L.withConstants Names)) :
    Structure.{u, v, w, x} L where
  toPrestructure := N.toPrestructure.constantsReduct
  eq_of_nndist_eq_zero := N.eq_of_nndist_eq_zero

end Structure

namespace Context.Variable

/-- Regard a base-language variable as the corresponding variable after
adjoining constants. -/
def liftConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ}
    {domain : Context L arity} {sort : L.SortType} :
    Context.Variable (L := L) domain sort →
      Context.Variable (L := L.withConstants Names) domain sort
  | .ofIndex i => .ofIndex i

end Context.Variable

namespace Term

/-- Regard a term of the base language as a term after adjoining constants. -/
def liftConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ} {domain : Context L arity} :
    {sort : L.SortType} → Term L domain sort →
      Term (L.withConstants Names) domain sort
  | _, .variable (.ofIndex i) => .variable (.ofIndex i)
  | _, .func symbol arguments =>
      .func (.base symbol) (fun i ↦ (arguments i).liftConstants)

/-- The term denoting one newly adjoined constant. -/
def namedConstant {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ} {domain : Context L arity}
    {sort : L.SortType} (name : Names sort) :
    Term (L.withConstants Names) domain sort :=
  .func (.named name) (fun i ↦ Fin.elim0 i)

@[simp]
theorem realize_liftConstants {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
    (term : Term L domain sort) (a : M.Assignment domain) :
    term.liftConstants.realize (M.withConstants interpret) a =
      term.realize M a := by
  induction term with
  | «variable» var =>
      cases var
      rfl
  | func symbol arguments induction =>
      simp only [liftConstants, realize, Prestructure.withConstants]
      apply congrArg (M.functionInterpretation symbol)
      funext i
      exact induction i

@[simp]
theorem realize_namedConstant {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
    (name : Names sort) (a : (M.withConstants interpret).Assignment domain) :
    (namedConstant name).realize (M.withConstants interpret) a =
      interpret sort name :=
  rfl

@[simp]
theorem realize_liftConstants_constantsReduct {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names))
    {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
    (term : Term L domain sort)
    (a : N.constantsReduct.Assignment domain) :
    term.liftConstants.realize N a =
      term.realize N.constantsReduct a := by
  induction term with
  | «variable» var =>
      cases var
      rfl
  | func symbol arguments induction =>
      simp only [liftConstants, realize, Prestructure.constantsReduct]
      apply congrArg (N.functionInterpretation (.base symbol))
      funext i
      exact induction i

end Term

namespace Formula

/-- Regard a formula of the base language as a formula after adjoining
constants. -/
def liftConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ} {domain : Context L arity} :
    Formula L domain → Formula (L.withConstants Names) domain
  | .distance left right =>
      .distance left.liftConstants right.liftConstants
  | .predicate symbol arguments =>
      .predicate symbol (fun i ↦ (arguments i).liftConstants)
  | .constant value => .constant value
  | .connective gate children =>
      .connective gate (fun i ↦ (children i).liftConstants)
  | .iSup sort body => .iSup sort body.liftConstants
  | .iInf sort body => .iInf sort body.liftConstants

@[simp]
theorem realize_liftConstants {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain) (a : M.Assignment domain) :
    formula.liftConstants.realize (M.withConstants interpret) a =
      formula.realize M a := by
  induction formula with
  | distance left right =>
      simp only [liftConstants, realize, Term.realize_liftConstants]
      apply Subtype.ext
      rfl
  | predicate symbol arguments =>
      simp only [liftConstants, realize, Prestructure.withConstants]
      apply congrArg (M.predicateInterpretation symbol)
      funext i
      exact Term.realize_liftConstants M interpret (arguments i) a
  | constant value => rfl
  | connective gate children induction =>
      simp only [liftConstants, realize]
      apply congrArg gate
      funext i
      exact induction i a
  | iSup sort body induction =>
      simp only [liftConstants, realize]
      apply iSup_congr
      intro value
      exact induction (Fin.cons value a)
  | iInf sort body induction =>
      simp only [liftConstants, realize]
      apply iInf_congr
      intro value
      exact induction (Fin.cons value a)

/-- The substitution that replaces every variable by its corresponding newly
adjoined constant.  This is stated separately because variables remember the
universe of their ambient signature, even when the base and expanded contexts
have definitionally equal sort functions. -/
def closeWithConstantsSubstitution {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ} {domain : Context L arity}
    (names : Assignment Names domain) :
    Term.Substitution (L := L.withConstants Names) domain
      (Context.empty (L.withConstants Names))
  | _, .ofIndex i => Term.namedConstant (names i)

/-- Close a formula by replacing its free variables with newly adjoined
constant names. -/
def closeWithConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain) (names : Assignment Names domain) :
    Formula.Sentence (L.withConstants Names) :=
  formula.liftConstants.substitute (closeWithConstantsSubstitution names)

@[simp]
theorem sentenceValue_closeWithConstants {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain) (names : Assignment Names domain) :
    Formula.sentenceValue (formula.closeWithConstants names)
        (M.withConstants interpret) =
      formula.realize M (fun i ↦ interpret (domain i) (names i)) := by
  rw [Formula.sentenceValue, closeWithConstants, Formula.realize_substitute]
  simpa only [Term.realize_namedConstant] using
    Formula.realize_liftConstants M interpret formula
      (fun i ↦ interpret (domain i) (names i))

@[simp]
theorem realize_liftConstants_constantsReduct {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names))
    {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain)
    (a : N.constantsReduct.Assignment domain) :
    formula.liftConstants.realize N a =
      formula.realize N.constantsReduct a := by
  induction formula with
  | distance left right =>
      simp only [liftConstants, realize,
        Term.realize_liftConstants_constantsReduct]
      apply Subtype.ext
      rfl
  | predicate symbol arguments =>
      simp only [liftConstants, realize, Prestructure.constantsReduct]
      apply congrArg (N.predicateInterpretation symbol)
      funext i
      exact Term.realize_liftConstants_constantsReduct N (arguments i) a
  | constant value => rfl
  | connective gate children induction =>
      simp only [liftConstants, realize]
      apply congrArg gate
      funext i
      exact induction i a
  | iSup sort body induction =>
      simp only [liftConstants, realize]
      apply iSup_congr
      intro value
      exact induction (Fin.cons value a)
  | iInf sort body induction =>
      simp only [liftConstants, realize]
      apply iInf_congr
      intro value
      exact induction (Fin.cons value a)

@[simp]
theorem sentenceValue_closeWithConstants_constantsReduct
    {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names))
    {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain) (names : Assignment Names domain) :
    Formula.sentenceValue (formula.closeWithConstants names) N =
      formula.realize N.constantsReduct
        (fun i ↦ N.namedConstantValue (names i)) := by
  rw [Formula.sentenceValue, closeWithConstants, Formula.realize_substitute]
  rw [Formula.realize_liftConstants_constantsReduct]
  apply congrArg (formula.realize N.constantsReduct)
  funext i
  simp only [closeWithConstantsSubstitution, Term.realize,
    Term.namedConstant, Prestructure.namedConstantValue]
  apply congrArg (N.functionInterpretation (.named (names i)))
  funext j
  exact Fin.elim0 j

end Formula

namespace Formula

/-- Evaluation of a base-language sentence is unchanged when it is lifted to
an arbitrary constant expansion and then read in the reduct. -/
@[simp]
theorem sentenceValue_liftConstants_constantsReduct
    {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names))
    (sentence : Formula.Sentence L) :
    Formula.sentenceValue (Formula.liftConstants (Names := Names) sentence) N =
      Formula.sentenceValue sentence N.constantsReduct := by
  exact Formula.realize_liftConstants_constantsReduct N sentence
    (fun i ↦ Fin.elim0 i)

end Formula

namespace ClosedCondition

/-- Regard a closed base-language condition as a condition after adjoining
constants. -/
def liftConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} :
    ClosedCondition L → ClosedCondition (L.withConstants Names)
  | .upper sentence threshold =>
      .upper (Formula.liftConstants (Names := Names) sentence) threshold
  | .lower sentence threshold =>
      .lower (Formula.liftConstants (Names := Names) sentence) threshold

@[simp]
theorem satisfiedBy_liftConstants_constantsReduct
    {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names))
    (condition : ClosedCondition L) :
    condition.liftConstants.SatisfiedBy N ↔
      condition.SatisfiedBy N.constantsReduct := by
  cases condition <;>
    simp only [liftConstants, SatisfiedBy,
      Formula.sentenceValue_liftConstants_constantsReduct]

end ClosedCondition

namespace Theory

/-- Lift a base-language theory to a language with arbitrary new constants. -/
def liftConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} (theory : Theory L) :
    Theory (L.withConstants Names) :=
  ClosedCondition.liftConstants '' theory

/-- Models of a lifted theory are exactly the constant expansions whose
reducts model the original theory. -/
theorem models_liftConstants_iff_constantsReduct
    {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
    (theory : Theory L)
    (N : Prestructure.{u, max u v z, w, x} (L.withConstants Names)) :
    Theory.Models (Theory.liftConstants (Names := Names) theory) N ↔
      Theory.Models theory N.constantsReduct := by
  constructor
  · intro hmodels condition hcondition
    apply (condition.satisfiedBy_liftConstants_constantsReduct N).mp
    exact hmodels condition.liftConstants ⟨condition, hcondition, rfl⟩
  · intro hmodels condition hcondition
    obtain ⟨baseCondition, hbaseCondition, rfl⟩ := hcondition
    apply (baseCondition.satisfiedBy_liftConstants_constantsReduct N).mpr
    exact hmodels baseCondition hbaseCondition

end Theory

end

end ContinuousLogic
