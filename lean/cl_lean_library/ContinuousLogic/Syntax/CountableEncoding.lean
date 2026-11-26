import ContinuousLogic.Syntax.Countable
import Mathlib.Tactic.DeriveCountable

/-!
# Countability of intrinsically typed rational syntax

This module bundles the total symbol families of a many-sorted signature and
constructs explicit raw tree encodings for intrinsically typed terms and
rational formulas.  Injectivity on every fixed typed fiber yields countability
from countability of the total sort, function-symbol, and predicate-symbol
families.
-/

namespace ContinuousLogic

universe u v w x

namespace Signature

/-- All function symbols of a many-sorted signature, with their indices. -/
def FunctionSymbol (L : Signature.{u, v, w}) :=
  Σ arity : ℕ, Σ domain : Context L arity,
    Σ codomain : L.SortType, L.Function domain codomain

/-- All predicate symbols of a many-sorted signature, with their indices. -/
def PredicateSymbol (L : Signature.{u, v, w}) :=
  Σ arity : ℕ, Σ domain : Context L arity, L.Predicate domain

/-- A fixed function-symbol fiber is countable when the total function-symbol
family is countable. -/
@[reducible] def countableFunctionOfTotal (L : Signature.{u, v, w})
    [Countable L.FunctionSymbol] {arity : ℕ} {domain : Context L arity}
    {codomain : L.SortType} : Countable (L.Function domain codomain) := by
  let totalCountable : Countable L.FunctionSymbol := inferInstance
  exact @Function.Injective.countable _ L.FunctionSymbol totalCountable
    (fun symbol ↦ (⟨arity, domain, codomain, symbol⟩ : L.FunctionSymbol)) <| by
      intro first second equality
      cases equality
      rfl

/-- A fixed predicate-symbol fiber is countable when the total predicate-
symbol family is countable. -/
@[reducible] def countablePredicateOfTotal (L : Signature.{u, v, w})
    [Countable L.PredicateSymbol] {arity : ℕ} {domain : Context L arity} :
    Countable (L.Predicate domain) := by
  let totalCountable : Countable L.PredicateSymbol := inferInstance
  exact @Function.Injective.countable _ L.PredicateSymbol totalCountable
    (fun symbol ↦ (⟨arity, domain, symbol⟩ : L.PredicateSymbol)) <| by
      intro first second equality
      cases equality
      rfl

end Signature

mutual

inductive RawTerm (VariableSymbol : Type u) (FunctionSymbol : Type v) where
  | variable : VariableSymbol → RawTerm VariableSymbol FunctionSymbol
  | function : FunctionSymbol → RawTermList VariableSymbol FunctionSymbol →
      RawTerm VariableSymbol FunctionSymbol

inductive RawTermList (VariableSymbol : Type u) (FunctionSymbol : Type v) where
  | nil : RawTermList VariableSymbol FunctionSymbol
  | cons : RawTerm VariableSymbol FunctionSymbol →
      RawTermList VariableSymbol FunctionSymbol →
      RawTermList VariableSymbol FunctionSymbol

end

deriving instance Countable for RawTerm, RawTermList

namespace RawTermList

/-- Encode a finite tuple of raw terms as a directly recursive list. -/
def ofFn {VariableSymbol : Type u} {FunctionSymbol : Type v} :
    {arity : ℕ} → (Fin arity → RawTerm VariableSymbol FunctionSymbol) →
      RawTermList VariableSymbol FunctionSymbol
  | 0, _ => .nil
  | _ + 1, terms => .cons (terms 0) (ofFn fun i ↦ terms i.succ)

/-- `ofFn` retains every coordinate of a finite tuple. -/
theorem ofFn_injective {VariableSymbol : Type u} {FunctionSymbol : Type v}
    {arity : ℕ} :
    Function.Injective
      (ofFn : (Fin arity → RawTerm VariableSymbol FunctionSymbol) →
        RawTermList VariableSymbol FunctionSymbol) := by
  induction arity with
  | zero =>
      intro first second _
      funext i
      exact Fin.elim0 i
  | succ arity induction =>
      intro first second equality
      change (.cons (first 0) (ofFn fun i : Fin arity ↦ first i.succ) :
        RawTermList VariableSymbol FunctionSymbol) =
        .cons (second 0) (ofFn fun i : Fin arity ↦ second i.succ) at equality
      injection equality with head tail
      have tails : (fun i : Fin arity ↦ first i.succ) =
          (fun i : Fin arity ↦ second i.succ) :=
        induction tail
      funext i
      exact Fin.cases head (fun j ↦ congrFun tails j) i

end RawTermList

namespace Term

/-- All intrinsically typed variables in one fixed context. -/
def VariableSymbol {L : Signature.{u, v, w}} {arity : ℕ}
    (Γ : Context L arity) :=
  Σ sort : L.SortType, Context.Variable Γ sort

namespace VariableSymbol

/-- Recover the finite coordinate represented by a bundled variable. -/
def index {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity} :
    VariableSymbol Γ → Fin arity
  | ⟨_, .ofIndex i⟩ => i

theorem index_injective {L : Signature.{u, v, w}} {arity : ℕ}
    {Γ : Context L arity} : Function.Injective (index (Γ := Γ)) := by
  rintro ⟨_, first⟩ ⟨_, second⟩ equality
  cases first with
  | ofIndex first =>
      cases second with
      | ofIndex second =>
          change first = second at equality
          cases equality
          rfl

instance {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity} :
    Countable (VariableSymbol Γ) :=
  index_injective.countable

end VariableSymbol

/-- Erase intrinsic term indices while retaining the fully bundled function
symbols. -/
def raw {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity} {sort} :
    Term L Γ sort → RawTerm (VariableSymbol Γ) L.FunctionSymbol
  | .variable var => .variable ⟨_, var⟩
  | .func symbol arguments =>
      .function ⟨_, _, _, symbol⟩
        (RawTermList.ofFn fun i ↦ (arguments i).raw)

/-- Raw erasure is injective on every fixed typed term fiber. -/
theorem raw_injective {L : Signature.{u, v, w}} {arity : ℕ}
    {Γ : Context L arity} {sort : L.SortType} :
    Function.Injective
      (raw : Term L Γ sort → RawTerm (VariableSymbol Γ) L.FunctionSymbol) := by
  intro first
  induction first with
  | «variable» var =>
      intro second equality
      cases second with
      | «variable» other =>
          simp only [raw] at equality
          injection equality with hvariable
          have hvar : HEq var other := (Sigma.mk.inj_iff.mp hvariable).2
          cases eq_of_heq hvar
          rfl
      | func symbol arguments =>
          simp only [raw] at equality
          cases equality
  | func symbol arguments induction =>
      intro second equality
      cases second with
      | «variable» other =>
          simp only [raw] at equality
          cases equality
      | @func symbolArity domain codomain otherSymbol otherArguments =>
          simp only [raw] at equality
          injection equality with symbols argumentLists
          cases symbols
          have rawArguments :
              (fun i ↦ (arguments i).raw) =
                (fun i ↦ (otherArguments i).raw) :=
            RawTermList.ofFn_injective argumentLists
          apply congrArg (Term.func symbol)
          funext i
          exact induction i (congrFun rawArguments i)

/-- Typed terms over a countable total function-symbol family are countable. -/
instance countable {L : Signature.{u, v, w}} {arity : ℕ}
    {Γ : Context L arity} {sort : L.SortType}
    [Countable L.FunctionSymbol] : Countable (Term L Γ sort) :=
  raw_injective.countable

end Term

namespace Signature

/-- All typed terms over all finite contexts of a signature. -/
def TermSymbol (L : Signature.{u, v, w}) :=
  Σ arity : ℕ, Σ context : Context L arity,
    Σ sort : L.SortType, Term L context sort

/-- The total family of typed terms is countable for a countable sort family
and total function-symbol family. -/
instance countableTermSymbol (L : Signature.{u, v, w})
    [Countable L.SortType] [Countable L.FunctionSymbol] :
    Countable L.TermSymbol := by
  change Countable (Σ arity : ℕ, Σ context : Context L arity,
    Σ sort : L.SortType, Term L context sort)
  infer_instance

/-- Bundling terms at fixed indices is injective. -/
theorem termSymbol_mk_injective (L : Signature.{u, v, w})
    {arity : ℕ} {context : Context L arity} {sort : L.SortType} :
    Function.Injective
      (fun term : Term L context sort ↦
        (⟨arity, context, sort, term⟩ : L.TermSymbol)) := by
  intro first second equality
  cases equality
  rfl

/-- Bundling predicate symbols at fixed indices is injective. -/
theorem predicateSymbol_mk_injective (L : Signature.{u, v, w})
    {arity : ℕ} {domain : Context L arity} :
    Function.Injective
      (fun symbol : L.Predicate domain ↦
        (⟨arity, domain, symbol⟩ : L.PredicateSymbol)) := by
  intro first second equality
  cases equality
  rfl

end Signature

mutual

inductive RawRationalFormula (SortCode : Type u) (TermSymbol : Type x)
    (PredicateSymbol : Type w) where
  | distance : SortCode → TermSymbol → TermSymbol →
      RawRationalFormula SortCode TermSymbol PredicateSymbol
  | predicate : PredicateSymbol → List TermSymbol →
      RawRationalFormula SortCode TermSymbol PredicateSymbol
  | constant : ℚ → RawRationalFormula SortCode TermSymbol PredicateSymbol
  | connective : (Σ arity : ℕ, RationalLatticeCode arity) →
      RawRationalFormulaList SortCode TermSymbol PredicateSymbol →
      RawRationalFormula SortCode TermSymbol PredicateSymbol
  | iSup : SortCode → RawRationalFormula SortCode TermSymbol PredicateSymbol →
      RawRationalFormula SortCode TermSymbol PredicateSymbol
  | iInf : SortCode → RawRationalFormula SortCode TermSymbol PredicateSymbol →
      RawRationalFormula SortCode TermSymbol PredicateSymbol

inductive RawRationalFormulaList (SortCode : Type u) (TermSymbol : Type x)
    (PredicateSymbol : Type w) where
  | nil : RawRationalFormulaList SortCode TermSymbol PredicateSymbol
  | cons : RawRationalFormula SortCode TermSymbol PredicateSymbol →
      RawRationalFormulaList SortCode TermSymbol PredicateSymbol →
      RawRationalFormulaList SortCode TermSymbol PredicateSymbol

end


deriving instance Countable for RawRationalFormula, RawRationalFormulaList

namespace RawRationalFormulaList

/-- Encode a finite tuple of raw rational formulas as a directly recursive
list. -/
def ofFn {SortCode : Type u} {TermSymbol : Type x} {PredicateSymbol : Type w} :
    {arity : ℕ} →
      (Fin arity → RawRationalFormula SortCode TermSymbol PredicateSymbol) →
      RawRationalFormulaList SortCode TermSymbol PredicateSymbol
  | 0, _ => .nil
  | _ + 1, formulas => .cons (formulas 0) (ofFn fun i ↦ formulas i.succ)

/-- `ofFn` retains every coordinate of a finite formula tuple. -/
theorem ofFn_injective {SortCode : Type u} {TermSymbol : Type x}
    {PredicateSymbol : Type w} {arity : ℕ} :
    Function.Injective
      (ofFn :
        (Fin arity → RawRationalFormula SortCode TermSymbol PredicateSymbol) →
        RawRationalFormulaList SortCode TermSymbol PredicateSymbol) := by
  induction arity with
  | zero =>
      intro first second _
      funext i
      exact Fin.elim0 i
  | succ arity induction =>
      intro first second equality
      change (.cons (first 0) (ofFn fun i : Fin arity ↦ first i.succ) :
        RawRationalFormulaList SortCode TermSymbol PredicateSymbol) =
        .cons (second 0) (ofFn fun i : Fin arity ↦ second i.succ) at equality
      injection equality with head tail
      have tails : (fun i : Fin arity ↦ first i.succ) =
          (fun i : Fin arity ↦ second i.succ) :=
        induction tail
      funext i
      exact Fin.cases head (fun j ↦ congrFun tails j) i

end RawRationalFormulaList

namespace RationalFormula

/-- Erase formula indices while retaining fully bundled terms and predicate
symbols. -/
def raw {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity} :
    RationalFormula L Γ →
      RawRationalFormula L.SortType L.TermSymbol L.PredicateSymbol
  | .distance (sort := sort) left right =>
      .distance sort ⟨arity, Γ, sort, left⟩ ⟨arity, Γ, sort, right⟩
  | .predicate (symbolArity := symbolArity) (domain := domain) symbol arguments =>
      .predicate ⟨symbolArity, domain, symbol⟩
        (List.ofFn fun i ↦ ⟨arity, Γ, domain i, arguments i⟩)
  | .constant value => .constant value
  | .connective (connectiveArity := connectiveArity) code children =>
      .connective ⟨connectiveArity, code⟩
        (RawRationalFormulaList.ofFn fun i ↦ (children i).raw)
  | .iSup sort body => .iSup sort body.raw
  | .iInf sort body => .iInf sort body.raw

/-- Raw erasure is injective on every fixed typed rational-formula fiber. -/
theorem raw_injective {L : Signature.{u, v, w}} {arity : ℕ}
    {Γ : Context L arity} :
    Function.Injective
      (raw : RationalFormula L Γ →
        RawRationalFormula L.SortType L.TermSymbol L.PredicateSymbol) := by
  intro first
  induction first with
  | distance left right =>
      intro second equality
      cases second with
      | distance otherLeft otherRight =>
          simp only [raw] at equality
          injection equality with sorts leftTerms rightTerms
          cases sorts
          have leftEquality := L.termSymbol_mk_injective leftTerms
          have rightEquality := L.termSymbol_mk_injective rightTerms
          cases leftEquality
          cases rightEquality
          rfl
      | predicate symbol arguments => simp only [raw] at equality; cases equality
      | constant value => simp only [raw] at equality; cases equality
      | connective code children => simp only [raw] at equality; cases equality
      | iSup sort body => simp only [raw] at equality; cases equality
      | iInf sort body => simp only [raw] at equality; cases equality
  | @predicate formulaArity formulaContext symbolArity domain symbol arguments =>
      intro second equality
      cases second with
      | distance left right => simp only [raw] at equality; cases equality
      | predicate otherSymbol otherArguments =>
          simp only [raw] at equality
          injection equality with symbols argumentLists
          cases symbols
          have rawArguments :
              (fun i ↦ (⟨formulaArity, formulaContext, domain i, arguments i⟩ :
                L.TermSymbol)) =
                (fun i ↦ (⟨formulaArity, formulaContext, domain i,
                  otherArguments i⟩ : L.TermSymbol)) :=
            List.ofFn_injective argumentLists
          apply congrArg (RationalFormula.predicate symbol)
          funext i
          exact L.termSymbol_mk_injective (congrFun rawArguments i)
      | constant value => simp only [raw] at equality; cases equality
      | connective code children => simp only [raw] at equality; cases equality
      | iSup sort body => simp only [raw] at equality; cases equality
      | iInf sort body => simp only [raw] at equality; cases equality
  | constant value =>
      intro second equality
      cases second with
      | distance left right => simp only [raw] at equality; cases equality
      | predicate symbol arguments => simp only [raw] at equality; cases equality
      | constant other =>
          simp only [raw] at equality
          injection equality with values
          cases values
          rfl
      | connective code children => simp only [raw] at equality; cases equality
      | iSup sort body => simp only [raw] at equality; cases equality
      | iInf sort body => simp only [raw] at equality; cases equality
  | connective code children induction =>
      intro second equality
      cases second with
      | distance left right => simp only [raw] at equality; cases equality
      | predicate symbol arguments => simp only [raw] at equality; cases equality
      | constant value => simp only [raw] at equality; cases equality
      | connective otherCode otherChildren =>
          simp only [raw] at equality
          injection equality with codes childLists
          cases codes
          have rawChildren : (fun i ↦ (children i).raw) =
              (fun i ↦ (otherChildren i).raw) :=
            RawRationalFormulaList.ofFn_injective childLists
          apply congrArg (RationalFormula.connective code)
          funext i
          exact induction i (congrFun rawChildren i)
      | iSup sort body => simp only [raw] at equality; cases equality
      | iInf sort body => simp only [raw] at equality; cases equality
  | iSup sort body induction =>
      intro second equality
      cases second with
      | distance left right => simp only [raw] at equality; cases equality
      | predicate symbol arguments => simp only [raw] at equality; cases equality
      | constant value => simp only [raw] at equality; cases equality
      | connective code children => simp only [raw] at equality; cases equality
      | iSup otherSort otherBody =>
          simp only [raw] at equality
          injection equality with sorts bodies
          cases sorts
          cases induction bodies
          rfl
      | iInf otherSort otherBody => simp only [raw] at equality; cases equality
  | iInf sort body induction =>
      intro second equality
      cases second with
      | distance left right => simp only [raw] at equality; cases equality
      | predicate symbol arguments => simp only [raw] at equality; cases equality
      | constant value => simp only [raw] at equality; cases equality
      | connective code children => simp only [raw] at equality; cases equality
      | iSup otherSort otherBody => simp only [raw] at equality; cases equality
      | iInf otherSort otherBody =>
          simp only [raw] at equality
          injection equality with sorts bodies
          cases sorts
          cases induction bodies
          rfl

/-- Rational formulas over countable total symbol families are countable. -/
instance countable {L : Signature.{u, v, w}} {arity : ℕ}
    {Γ : Context L arity} [Countable L.SortType]
    [Countable L.FunctionSymbol] [Countable L.PredicateSymbol] :
    Countable (RationalFormula L Γ) :=
  raw_injective.countable

end RationalFormula

end ContinuousLogic
