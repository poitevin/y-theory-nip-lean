import ContinuousLogic.Structure

/-!
# Intrinsically typed terms

Variables are indexed by their semantic sort, so renaming and simultaneous
substitution preserve typing by construction.  Function application accepts a
dependent tuple of argument terms matching the symbol's declared domain.

Terms evaluate in every prestructure.  Their recursively computed direct
distance control is obtained by summing the argument controls and composing
with the function symbol's prescribed control.
-/

namespace ContinuousLogic

universe u v w x

namespace Context

/-- A variable in `Γ`, intrinsically indexed by its sort. -/
inductive Variable {L : Signature.{u, v, w}} {arity : ℕ}
    (Γ : Context L arity) : L.SortType → Type
  | ofIndex (i : Fin arity) : Variable Γ (Γ i)

namespace Variable

/-- Read an intrinsically typed variable from a dependent assignment. -/
def lookup {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity}
    {Carrier : L.SortType → Type x} (assignment : Assignment Carrier Γ) :
    {sort : L.SortType} → Variable Γ sort → Carrier sort
  | _, .ofIndex i => assignment i

/-- Regard an old variable as a variable after adding a new one at index
zero. -/
def weaken {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity}
    {sort : L.SortType} (newSort : L.SortType) :
    Variable Γ sort → Variable (Context.cons newSort Γ) sort
  | .ofIndex i => .ofIndex i.succ

end Variable

/-- A sort-preserving map between the variables of two contexts. -/
abbrev Renaming {L : Signature.{u, v, w}} {n m : ℕ}
    (Γ : Context L n) (Δ : Context L m) :=
  ∀ {sort}, Variable Γ sort → Variable Δ sort

namespace Renaming

/-- Identity renaming. -/
def id {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n} : Renaming Γ Γ :=
  fun var ↦ var

/-- Composition of sort-preserving renamings. -/
def comp {L : Signature.{u, v, w}} {n m k : ℕ}
    {Γ : Context L n} {Δ : Context L m} {Θ : Context L k}
    (second : Renaming Δ Θ) (first : Renaming Γ Δ) : Renaming Γ Θ :=
  fun var ↦ second (first var)

/-- Pull a dependent assignment back along a sort-preserving variable
renaming. -/
def pullAssignment {L : Signature.{u, v, w}} {n m : ℕ}
    {domain : Context L n} {otherDomain : Context L m}
    (map : Renaming domain otherDomain)
    {Carrier : L.SortType → Type x}
    (assignment : Assignment Carrier otherDomain) :
    Assignment Carrier domain :=
  fun i ↦ (map (.ofIndex i)).lookup assignment

@[simp]
theorem pullAssignment_apply {L : Signature.{u, v, w}} {n m : ℕ}
    {domain : Context L n} {otherDomain : Context L m}
    (map : Renaming domain otherDomain)
    {Carrier : L.SortType → Type x}
    (assignment : Assignment Carrier otherDomain) (i : Fin n) :
    map.pullAssignment assignment i =
      (map (.ofIndex i)).lookup assignment :=
  rfl

/-- A renaming has assignment extensions in a carrier family when every
assignment on its source is the pullback of an assignment on its target.
This is the exact semantic splitting condition needed for surjectivity of
variable-coordinate restriction. -/
def HasAssignmentExtension {L : Signature.{u, v, w}} {n m : ℕ}
    {domain : Context L n} {otherDomain : Context L m}
    (map : Renaming domain otherDomain)
    (Carrier : L.SortType → Type x) : Prop :=
  Function.Surjective
    (pullAssignment map :
      Assignment Carrier otherDomain → Assignment Carrier domain)

/-- The canonical renaming into a context extended at index zero. -/
def weaken {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
    (newSort : L.SortType) : Renaming Γ (Context.cons newSort Γ) :=
  fun var ↦ var.weaken newSort

/-- Extend a renaming under one new variable, fixing the new variable. -/
def lift {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (newSort : L.SortType)
    (ρ : Renaming Γ Δ) :
    Renaming (Context.cons newSort Γ) (Context.cons newSort Δ)
  | _, .ofIndex i =>
      Fin.cases (.ofIndex 0) (fun j ↦ (ρ (.ofIndex j)).weaken newSort) i

end Renaming

end Context

/-- Terms over a many-sorted signature, intrinsically indexed by their output
sort. -/
inductive Term (L : Signature.{u, v, w}) {arity : ℕ}
    (Γ : Context L arity) : L.SortType → Type (max u v)
  | variable {sort} (var : Context.Variable Γ sort) : Term L Γ sort
  | func {symbolArity domain codomain}
      (symbol : L.Function (arity := symbolArity) domain codomain)
      (arguments : ∀ i, Term L Γ (domain i)) : Term L Γ codomain

namespace Term

/-- A simultaneous, sort-preserving substitution of terms for variables. -/
abbrev Substitution {L : Signature.{u, v, w}} {n m : ℕ}
    (Γ : Context L n) (Δ : Context L m) :=
  ∀ {sort}, Context.Variable Γ sort → Term L Δ sort

/-- Rename all variables in a term. -/
@[simp]
def rename {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (ρ : Context.Renaming Γ Δ) :
    {sort : L.SortType} → Term L Γ sort → Term L Δ sort
  | _, .variable var => .variable (ρ var)
  | _, .func symbol arguments =>
      .func symbol (fun i ↦ (arguments i).rename ρ)

namespace Substitution

/-- Extend a simultaneous substitution under one new variable, fixing that
variable and weakening every replacement term. -/
def lift {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (newSort : L.SortType)
    (σ : Substitution Γ Δ) :
    Substitution (Context.cons newSort Γ) (Context.cons newSort Δ)
  | _, .ofIndex i =>
      Fin.cases (.variable (.ofIndex 0))
        (fun j ↦ (σ (.ofIndex j)).rename (Context.Renaming.weaken newSort)) i

end Substitution

/-- Simultaneously substitute terms for all variables. -/
@[simp]
def substitute {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (substitution : Substitution Γ Δ) :
    {sort : L.SortType} → Term L Γ sort → Term L Δ sort
  | _, .variable var => substitution var
  | _, .func symbol arguments =>
      .func symbol (fun i ↦ (arguments i).substitute substitution)

/-- Renaming by the identity map does not change a term. -/
theorem rename_id {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
    {sort} (term : Term L Γ sort) : term.rename Context.Renaming.id = term := by
  induction term with
  | «variable» var => rfl
  | func symbol arguments induction =>
      apply congrArg (Term.func symbol)
      funext i
      exact induction i

/-- Consecutive renamings compose syntactically. -/
theorem rename_rename {L : Signature.{u, v, w}} {n m k : ℕ}
    {Γ : Context L n} {Δ : Context L m} {Θ : Context L k} {sort}
    (term : Term L Γ sort) (first : Context.Renaming Γ Δ)
    (second : Context.Renaming Δ Θ) :
    (term.rename first).rename second =
      term.rename (Context.Renaming.comp second first) := by
  induction term with
  | «variable» var => rfl
  | func symbol arguments induction =>
      apply congrArg (Term.func symbol)
      funext i
      exact induction i

/-- Substitution by the corresponding variables is the identity. -/
theorem substitute_variables {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} {sort} (term : Term L Γ sort) :
    term.substitute (fun var ↦ .variable var) = term := by
  induction term with
  | «variable» var => rfl
  | func symbol arguments induction =>
      apply congrArg (Term.func symbol)
      funext i
      exact induction i

/-- Consecutive simultaneous substitutions compose syntactically. -/
theorem substitute_substitute {L : Signature.{u, v, w}} {n m k : ℕ}
    {Γ : Context L n} {Δ : Context L m} {Θ : Context L k} {sort}
    (term : Term L Γ sort) (first : Substitution Γ Δ)
    (second : Substitution Δ Θ) :
    (term.substitute first).substitute second =
      term.substitute (fun var ↦ (first var).substitute second) := by
  induction term with
  | «variable» var => rfl
  | func symbol arguments induction =>
      apply congrArg (Term.func symbol)
      funext i
      exact induction i

/-- Renaming is the special case of substitution by variables. -/
theorem rename_eq_substitute {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} {sort}
    (term : Term L Γ sort) (ρ : Context.Renaming Γ Δ) :
    term.rename ρ =
      term.substitute (fun var ↦ .variable (ρ var)) := by
  induction term with
  | «variable» var => rfl
  | func symbol arguments induction =>
      apply congrArg (Term.func symbol)
      funext i
      exact induction i

/-- Evaluation of a term in a prestructure. -/
@[simp]
def realize {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
    (M : Prestructure.{u, v, w, x} L) :
    {sort : L.SortType} → Term L Γ sort → M.Assignment Γ → M.Carrier sort
  | _, .variable (.ofIndex i), assignment => assignment i
  | _, .func symbol arguments, assignment =>
      M.functionInterpretation symbol fun i ↦ (arguments i).realize M assignment

@[simp]
theorem realize_variable {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} {sort} (var : Context.Variable Γ sort)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment Γ) :
    (Term.variable var).realize M assignment = var.lookup assignment := by
  cases var
  rfl

/-- Evaluation commutes exactly with simultaneous substitution. -/
theorem realize_substitute {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} {sort}
    (term : Term L Γ sort) (M : Prestructure.{u, v, w, x} L)
    (substitution : Substitution Γ Δ) (assignment : M.Assignment Δ) :
    (term.substitute substitution).realize M assignment =
      term.realize M (fun i ↦ (substitution (.ofIndex i)).realize M assignment) := by
  induction term with
  | «variable» var =>
      cases var
      rfl
  | func symbol arguments induction =>
      apply congrArg (M.functionInterpretation symbol)
      funext i
      exact induction i

/-- Evaluation after renaming is evaluation at the renamed assignment. -/
theorem realize_rename {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} {sort}
    (term : Term L Γ sort) (M : Prestructure.{u, v, w, x} L)
    (ρ : Context.Renaming Γ Δ) (assignment : M.Assignment Δ) :
    (term.rename ρ).realize M assignment =
      term.realize M (fun i ↦ (ρ (.ofIndex i)).lookup assignment) := by
  rw [term.rename_eq_substitute]
  simpa only [realize_variable] using
    term.realize_substitute M (fun var ↦ .variable (ρ var)) assignment

/-- Weakening a term and then evaluating in an extended assignment ignores
the new coordinate. -/
theorem realize_rename_weaken {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} {termSort} (term : Term L Γ termSort)
    (M : Prestructure.{u, v, w, x} L) (newSort : L.SortType)
    (newValue : M.Carrier newSort) (assignment : M.Assignment Γ) :
    (term.rename (Context.Renaming.weaken newSort)).realize M
        (Fin.cons newValue assignment) =
      term.realize M assignment := by
  rw [term.realize_rename]
  congr 1

/-- Evaluating a lifted substitution in an extended assignment fixes the new
coordinate and evaluates the old replacements in the old assignment. -/
theorem realize_lift_substitution {L : Signature.{u, v, w}} {n m : ℕ}
    {Γ : Context L n} {Δ : Context L m} (σ : Substitution Γ Δ)
    (M : Prestructure.{u, v, w, x} L) (newSort : L.SortType)
    (newValue : M.Carrier newSort) (assignment : M.Assignment Δ) :
    (fun i ↦ ((Substitution.lift newSort σ) (.ofIndex i)).realize M
      (Fin.cons newValue assignment)) =
      Fin.cons newValue
        (fun i ↦ (σ (.ofIndex i)).realize M assignment) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · exact (σ (.ofIndex j)).realize_rename_weaken M newSort newValue assignment

/-- The structure-independent direct distance control computed from a term. -/
@[simp]
def modulus {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n} :
    {sort : L.SortType} → Term L Γ sort → DistanceControl
  | _, .variable _ => DistanceControl.id
  | _, .func symbol arguments =>
      (L.functionModulus symbol).comp
        (DistanceControl.finSum fun i ↦ (arguments i).modulus)

/-- The recursively computed modulus controls term evaluation in every
prestructure. -/
theorem modulus_controls {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} {sort} (term : Term L Γ sort)
    (M : Prestructure.{u, v, w, x} L) :
    term.modulus.Controls (term.realize M) := by
  induction term with
  | «variable» var =>
      cases var with
      | ofIndex i =>
          intro a b
          exact nndist_le_pi_nndist a b i
  | func symbol arguments induction =>
      simpa [modulus, realize, Function.comp_def] using
        (M.function_controls symbol).comp
          (DistanceControl.finSum_controls
            (fun i ↦ (arguments i).modulus)
            (fun i assignment ↦ (arguments i).realize M assignment)
            induction)

/-- Term evaluation is uniformly continuous in its finite assignment. -/
theorem realize_uniformContinuous {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} {sort} (term : Term L Γ sort)
    (M : Prestructure.{u, v, w, x} L) :
    UniformContinuous (term.realize M) :=
  (term.modulus_controls M).uniformContinuous

end Term

end ContinuousLogic
