import ContinuousLogic.Syntax.Formula

/-!
# Finite iterated quantification

This module supplies context combinators and formulas for binding any finite
list of variables by nested infimum quantifiers.  Its semantic lemmas both
bound the iterated infimum by an arbitrary extension and recover an assignment
within any positive error while leaving a suffix assignment fixed.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x

namespace Context

/-- The list of sorts of a finite context, in variable order. -/
def sorts {L : Signature.{u, v, w}} :
    {arity : ℕ} → Context L arity → List L.SortType
  | 0, _ => []
  | arity + 1, domain =>
      domain 0 :: sorts (fun i : Fin arity ↦ domain i.succ)

/-- Prepend a list of sorts, in list order, to a finite context. -/
def prepend {L : Signature.{u, v, w}} (sorts : List L.SortType)
    {arity : ℕ} (domain : Context L arity) :
    Context L (arity + sorts.length) :=
  match sorts with
  | [] => domain
  | sort :: tail => Context.cons sort (prepend tail domain)

/-- Forget the prepended coordinates of an assignment. -/
def dropPrepend {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    (sorts : List L.SortType) → {arity : ℕ} →
      {domain : Context L arity} →
      M.Assignment (prepend sorts domain) → M.Assignment domain
  | [], _, _, assignment => assignment
  | _ :: tail, _, _, assignment =>
      dropPrepend M tail (fun i ↦ assignment i.succ)

/-- Concatenate an assignment to a context with an assignment to a suffix,
using the recursively prepended sort list. -/
def prependSortsAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    {arity : ℕ} → (domain : Context L arity) →
      M.Assignment domain → {suffixArity : ℕ} →
      (suffix : Context L suffixArity) → M.Assignment suffix →
      M.Assignment (prepend (sorts domain) suffix)
  | 0, _, _, _, _, suffixAssignment => suffixAssignment
  | arity + 1, domain, assignment, _, suffix, suffixAssignment =>
      Fin.cons (assignment 0)
        (prependSortsAssignment M (fun i : Fin arity ↦ domain i.succ)
          (fun i ↦ assignment i.succ) suffix suffixAssignment)

/-- Retain the coordinates corresponding to the prepended context sorts. -/
def takeSortsPrepend {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    {arity : ℕ} → (domain : Context L arity) →
      {suffixArity : ℕ} → {suffix : Context L suffixArity} →
      M.Assignment (prepend (sorts domain) suffix) → M.Assignment domain
  | 0, _, _, _, _ => fun i ↦ Fin.elim0 i
  | arity + 1, domain, _, suffix, assignment =>
      Fin.cons
        (Context.Variable.lookup assignment
          (Context.Variable.ofIndex
            (L := L)
            (Γ := Context.cons (domain 0)
              (prepend (sorts (fun i : Fin arity ↦ domain i.succ)) suffix)) 0))
        (takeSortsPrepend M (fun i : Fin arity ↦ domain i.succ)
          (suffix := suffix) (fun i ↦ assignment i.succ))

/-- Splitting an assignment into its prepended and suffix coordinates and
then concatenating them recovers the original assignment. -/
theorem prependSortsAssignment_take_drop
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L) :
    {arity : ℕ} → (domain : Context L arity) →
      {suffixArity : ℕ} → (suffix : Context L suffixArity) →
      (assignment : M.Assignment (prepend (sorts domain) suffix)) →
      prependSortsAssignment M domain
          (takeSortsPrepend M domain assignment) suffix
          (dropPrepend M (sorts domain) assignment) = assignment
  | 0, _, _, _, _ => rfl
  | arity + 1, domain, _, suffix, assignment => by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
          exact congrFun (prependSortsAssignment_take_drop M
            (fun j : Fin arity ↦ domain j.succ) suffix
            (fun j ↦ assignment j.succ)) i

@[simp]
theorem dropPrepend_prependSortsAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity : ℕ} (domain : Context L arity) (assignment : M.Assignment domain)
    {suffixArity : ℕ} (suffix : Context L suffixArity)
    (suffixAssignment : M.Assignment suffix) :
    dropPrepend M (sorts domain)
        (prependSortsAssignment M domain assignment suffix suffixAssignment) =
      suffixAssignment := by
  induction arity with
  | zero => rfl
  | succ arity induction =>
      exact induction (fun i ↦ domain i.succ) (fun i ↦ assignment i.succ)

end Context

namespace Context.Variable

/-- The corresponding variable after prepending a list of new sorts. -/
def prependSuffix {L : Signature.{u, v, w}}
    (sorts : List L.SortType) {arity : ℕ} {domain : Context L arity}
    {sort : L.SortType} :
    Context.Variable domain sort →
      Context.Variable (Context.prepend sorts domain) sort
  | var =>
      match sorts with
      | [] => var
      | head :: tail => (prependSuffix tail var).weaken head

/-- An original context variable in the context obtained by placing all
original sorts before an arbitrary suffix context. -/
def inSortsPrepend {L : Signature.{u, v, w}} :
    {arity : ℕ} → {domain : Context L arity} →
      {suffixArity : ℕ} → {suffix : Context L suffixArity} →
      {sort : L.SortType} → Context.Variable domain sort →
        Context.Variable (Context.prepend (Context.sorts domain) suffix) sort
  | 0, _, _, _, _, var => nomatch var
  | arity + 1, domain, _, suffix, _, var =>
      match var with
      | .ofIndex i =>
          Fin.cases
            (Context.Variable.ofIndex
              (L := L)
              (Γ := Context.cons (domain 0)
                (Context.prepend
                  (Context.sorts (fun k : Fin arity ↦ domain k.succ)) suffix)) 0)
            (fun j ↦
              (inSortsPrepend (domain := fun k ↦ domain k.succ)
                (suffix := suffix) (.ofIndex j)).weaken (domain 0)) i

@[simp]
theorem lookup_weaken_cons {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity} {sort newSort : L.SortType}
    (var : Context.Variable domain sort)
    {Carrier : L.SortType → Type x} (newValue : Carrier newSort)
    (assignment : Assignment Carrier domain) :
    Context.Variable.lookup (Fin.cons newValue assignment)
        (var.weaken newSort) =
      Context.Variable.lookup assignment var := by
  cases var
  rfl

@[simp]
theorem lookup_castSort {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity} {first second : L.SortType}
    (h : first = second) (var : Context.Variable domain first)
    {Carrier : L.SortType → Type x} (assignment : Assignment Carrier domain) :
    Context.Variable.lookup assignment (h ▸ var) =
      h ▸ Context.Variable.lookup assignment var := by
  cases h
  rfl

@[simp]
theorem prependSuffix_nil {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
    (var : Context.Variable domain sort) :
    var.prependSuffix [] = var :=
  rfl

@[simp]
theorem prependSuffix_cons {L : Signature.{u, v, w}}
    (head : L.SortType) (tail : List L.SortType)
    {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
    (var : Context.Variable domain sort) :
    var.prependSuffix (head :: tail) =
      (var.prependSuffix tail).weaken head :=
  rfl

theorem lookup_prependSuffix_prependSortsAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L) :
    {arity : ℕ} → (domain : Context L arity) →
      (assignment : M.Assignment domain) →
      {suffixArity : ℕ} → (suffix : Context L suffixArity) →
      (suffixAssignment : M.Assignment suffix) →
      {sort : L.SortType} → (var : Context.Variable suffix sort) →
      Context.Variable.lookup
          (Context.prependSortsAssignment M domain assignment
            suffix suffixAssignment)
          (var.prependSuffix (Context.sorts domain)) =
        Context.Variable.lookup suffixAssignment var
  | 0, _, _, _, _, _, _, _ => rfl
  | arity + 1, domain, assignment, _, suffix, suffixAssignment, _, var => by
      cases var with
      | ofIndex index =>
          rw [show (Context.Variable.ofIndex index).prependSuffix
              (Context.sorts domain) =
                ((Context.Variable.ofIndex index).prependSuffix
                  (Context.sorts (fun i : Fin arity ↦ domain i.succ))).weaken
                    (domain 0) from rfl]
          let tailDomain : Context L arity := fun i ↦ domain i.succ
          let tailAssignment : M.Assignment tailDomain :=
            fun i ↦ assignment i.succ
          let commonTail := Context.prependSortsAssignment M tailDomain
            tailAssignment suffix suffixAssignment
          have hweaken := lookup_weaken_cons
            (domain := Context.prepend (Context.sorts tailDomain) suffix)
            ((Context.Variable.ofIndex index).prependSuffix
              (Context.sorts tailDomain))
            (assignment 0) commonTail
          have hinduction := lookup_prependSuffix_prependSortsAssignment M
            tailDomain tailAssignment suffix suffixAssignment (.ofIndex index)
          simpa only [Context.prependSortsAssignment, tailDomain,
            tailAssignment, commonTail] using hweaken.trans hinduction

theorem lookup_inSortsPrepend_prependSortsAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L) :
    {arity : ℕ} → (domain : Context L arity) →
      (assignment : M.Assignment domain) →
      {suffixArity : ℕ} → (suffix : Context L suffixArity) →
      (suffixAssignment : M.Assignment suffix) →
      {sort : L.SortType} → (var : Context.Variable domain sort) →
      Context.Variable.lookup
          (Context.prependSortsAssignment M domain assignment
            suffix suffixAssignment)
          (var.inSortsPrepend (suffix := suffix)) =
        Context.Variable.lookup assignment var
  | 0, _, _, _, _, _, _, var => nomatch var
  | arity + 1, domain, assignment, _, suffix, suffixAssignment, _, var => by
      cases var with
      | ofIndex index =>
          cases index using Fin.cases with
          | zero => rfl
          | succ index =>
              let tailDomain : Context L arity := fun i ↦ domain i.succ
              let tailAssignment : M.Assignment tailDomain :=
                fun i ↦ assignment i.succ
              let commonTail := Context.prependSortsAssignment M tailDomain
                tailAssignment suffix suffixAssignment
              have hvar :
                  ((Context.Variable.ofIndex (L := L) (Γ := tailDomain) index)
                    |>.inSortsPrepend (suffix := suffix)).weaken (domain 0) =
                  (Context.Variable.ofIndex (L := L) (Γ := domain) index.succ
                    |>.inSortsPrepend (suffix := suffix)) := rfl
              have hweaken := lookup_weaken_cons
                (domain := Context.prepend (Context.sorts tailDomain) suffix)
                ((Context.Variable.ofIndex index).inSortsPrepend
                  (suffix := suffix))
                (assignment 0) commonTail
              have hinduction := lookup_inSortsPrepend_prependSortsAssignment M
                tailDomain tailAssignment suffix suffixAssignment
                (.ofIndex index)
              rw [← hvar]
              simpa only [Context.prependSortsAssignment, tailDomain,
                tailAssignment, commonTail] using hweaken.trans hinduction

end Context.Variable

namespace Context.Renaming

/-- The inclusion of a suffix into a context with finitely many prepended
variables has assignment extensions in every prestructure. -/
theorem prependSuffix_hasAssignmentExtension
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {prefixArity suffixArity : ℕ}
    (prefixDomain : Context L prefixArity)
    (suffixDomain : Context L suffixArity) :
    HasAssignmentExtension
      ((fun var ↦ var.prependSuffix (Context.sorts prefixDomain)) :
        Context.Renaming suffixDomain
          (Context.prepend (Context.sorts prefixDomain) suffixDomain))
        M.Carrier := by
  intro suffixAssignment
  let prefixAssignment : M.Assignment prefixDomain :=
    fun i ↦ Classical.choice (M.carrierNonempty (prefixDomain i))
  refine ⟨Context.prependSortsAssignment M prefixDomain prefixAssignment
    suffixDomain suffixAssignment, ?_⟩
  funext i
  exact Context.Variable.lookup_prependSuffix_prependSortsAssignment
    M prefixDomain prefixAssignment suffixDomain suffixAssignment (.ofIndex i)

end Context.Renaming

namespace Formula

/-- Transport a formula across equality of its typed contexts. -/
def castContext {L : Signature.{u, v, w}} {arity : ℕ}
    {first second : Context L arity} (h : first = second)
    (formula : Formula L first) : Formula L second :=
  h ▸ formula

@[simp]
theorem realize_castContext {L : Signature.{u, v, w}} {arity : ℕ}
    {first second : Context L arity} (h : first = second)
    (formula : Formula L first) (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment second) :
    (formula.castContext h).realize M assignment =
      formula.realize M (h ▸ assignment) := by
  subst h
  rfl

/-- The unique substitution from an empty source context. -/
def emptySubstitution {L : Signature.{u, v, w}}
    (domain : Context L 0) :
    Term.Substitution domain (Context.empty L)
  | _, .ofIndex i => Fin.elim0 i

/-- Re-express a nonempty context as its head followed by its tail. -/
def splitSubstitution {L : Signature.{u, v, w}} {arity : ℕ}
    (domain : Context L (arity + 1)) :
    Term.Substitution domain
      (Context.cons (domain 0) (fun i ↦ domain i.succ))
  | _, .ofIndex i =>
      Fin.cases (.variable (.ofIndex 0))
        (fun j ↦ .variable (.ofIndex j.succ)) i

/-- Bind every variable of a finite context by an infimum quantifier. -/
def iInfAll {L : Signature.{u, v, w}} :
    {arity : ℕ} → (domain : Context L arity) →
      Formula L domain → Formula.Sentence L
  | 0, domain, formula =>
      formula.substitute (emptySubstitution domain)
  | arity + 1, domain, formula =>
      let tail : Context L arity := fun i ↦ domain i.succ
      iInfAll tail (.iInf (domain 0)
        (formula.substitute (splitSubstitution domain)))

/-- Bind a list of prepended variables by infimum quantifiers. -/
def iInfList {L : Signature.{u, v, w}} :
    (sorts : List L.SortType) → {arity : ℕ} →
      (domain : Context L arity) →
      Formula L (Context.prepend sorts domain) → Formula L domain
  | [], _, _, formula => formula
  | sort :: tail, _, domain, formula =>
      iInfList tail domain (.iInf sort formula)

/-- The iterated infimum over prepended coordinates is bounded by every
extension of the fixed suffix assignment. -/
theorem iInfList_realize_le {L : Signature.{u, v, w}}
    (sorts : List L.SortType) {arity : ℕ} (domain : Context L arity)
    (formula : Formula L (Context.prepend sorts domain))
    (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment (Context.prepend sorts domain)) :
    (formula.iInfList sorts domain).realize M
        (Context.dropPrepend M sorts assignment) ≤
      formula.realize M assignment := by
  induction sorts with
  | nil => exact le_rfl
  | cons sort tail induction =>
      let tailAssignment : M.Assignment (Context.prepend tail domain) :=
        fun i ↦ assignment i.succ
      calc
        (formula.iInfList (sort :: tail) domain).realize M
            (Context.dropPrepend M (sort :: tail) assignment) =
          ((Formula.iInf sort formula).iInfList tail domain).realize M
            (Context.dropPrepend M tail tailAssignment) := rfl
        _ ≤ (Formula.iInf sort formula).realize M tailAssignment :=
          induction (Formula.iInf sort formula) tailAssignment
        _ = ⨅ value : M.Carrier sort,
            formula.realize M (Fin.cons value tailAssignment) := rfl
        _ ≤ formula.realize M (Fin.cons (assignment 0) tailAssignment) :=
          iInf_le _ (assignment 0)
        _ = formula.realize M assignment := by
          apply congrArg (formula.realize M)
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl

/-- Approximate an iterated finite infimum while keeping every suffix
coordinate fixed. -/
theorem exists_realize_lt_iInfList_add {L : Signature.{u, v, w}}
    (sorts : List L.SortType) {arity : ℕ} (domain : Context L arity)
    (formula : Formula L (Context.prepend sorts domain))
    (M : Prestructure.{u, v, w, x} L)
    (suffixAssignment : M.Assignment domain) (ε : ℝ) (hε : 0 < ε) :
    ∃ assignment : M.Assignment (Context.prepend sorts domain),
      Context.dropPrepend M sorts assignment = suffixAssignment ∧
      (formula.realize M assignment : ℝ) <
        ((formula.iInfList sorts domain).realize M suffixAssignment : ℝ) + ε := by
  induction sorts generalizing ε suffixAssignment with
  | nil =>
      refine ⟨suffixAssignment, rfl, ?_⟩
      exact lt_add_of_pos_right _ hε
  | cons sort tail induction =>
      have hhalf : 0 < ε / 2 := half_pos hε
      let quantified : Formula L (Context.prepend tail domain) :=
        .iInf sort formula
      obtain ⟨tailAssignment, hsuffix, htail⟩ :=
        induction quantified suffixAssignment (ε / 2) hhalf
      obtain ⟨value, hvalue⟩ := exists_lt_iInf_add
        (fun value : M.Carrier sort ↦
          formula.realize M (Fin.cons value tailAssignment))
        (ε / 2) hhalf
      refine ⟨Fin.cons value tailAssignment, hsuffix, ?_⟩
      change (formula.realize M (Fin.cons value tailAssignment) : ℝ) < _ at hvalue
      change ((↑(⨅ j : M.Carrier sort,
        formula.realize M (Fin.cons j tailAssignment)) : ℝ) < _) at htail
      change (formula.realize M (Fin.cons value tailAssignment) : ℝ) <
        ((quantified.iInfList tail domain).realize M suffixAssignment : ℝ) + ε
      linarith

/-- The fully quantified infimum is bounded by the value at every assignment. -/
theorem iInfAll_sentenceValue_le {L : Signature.{u, v, w}}
    {arity : ℕ} (domain : Context L arity) (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    (formula.iInfAll domain).sentenceValue M ≤
      formula.realize M assignment := by
  induction arity with
  | zero =>
      have hempty : assignment = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _
      subst hempty
      rw [iInfAll, Formula.sentenceValue, Formula.realize_substitute]
      apply le_of_eq
      apply congrArg (formula.realize M)
      exact Subsingleton.elim _ _
  | succ arity induction =>
      let tail : Context L arity := fun i ↦ domain i.succ
      let body : Formula L (Context.cons (domain 0) tail) :=
        formula.substitute (splitSubstitution domain)
      let tailAssignment : M.Assignment tail := fun i ↦ assignment i.succ
      calc
        (formula.iInfAll domain).sentenceValue M =
            ((Formula.iInf (domain 0) body).iInfAll tail).sentenceValue M := rfl
        _ ≤ (Formula.iInf (domain 0) body).realize M tailAssignment :=
          induction tail (Formula.iInf (domain 0) body) tailAssignment
        _ = ⨅ value : M.Carrier (domain 0),
            body.realize M (Fin.cons value tailAssignment) := rfl
        _ ≤ body.realize M (Fin.cons (assignment 0) tailAssignment) :=
          iInf_le _ (assignment 0)
        _ = formula.realize M assignment := by
          simp only [body, Formula.realize_substitute]
          apply congrArg (formula.realize M)
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl

/-- Every positive error admits one assignment whose value is within that
error above the fully quantified infimum. -/
theorem exists_realize_lt_iInfAll_add {L : Signature.{u, v, w}}
    {arity : ℕ} (domain : Context L arity) (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (ε : ℝ) (hε : 0 < ε) :
    ∃ assignment : M.Assignment domain,
      (formula.realize M assignment : ℝ) <
        ((formula.iInfAll domain).sentenceValue M : ℝ) + ε := by
  induction arity generalizing ε with
  | zero =>
      let assignment : M.Assignment domain := fun i ↦ Fin.elim0 i
      refine ⟨assignment, ?_⟩
      have heq : (formula.iInfAll domain).sentenceValue M =
          formula.realize M assignment := by
        rw [iInfAll, Formula.sentenceValue, Formula.realize_substitute]
        apply congrArg (formula.realize M)
        exact Subsingleton.elim _ _
      rw [heq]
      exact lt_add_of_pos_right _ hε
  | succ arity induction =>
      have hhalf : 0 < ε / 2 := half_pos hε
      let tail : Context L arity := fun i ↦ domain i.succ
      let body : Formula L (Context.cons (domain 0) tail) :=
        formula.substitute (splitSubstitution domain)
      let quantified : Formula L tail := .iInf (domain 0) body
      obtain ⟨tailAssignment, htail⟩ :=
        induction tail quantified (ε / 2) hhalf
      obtain ⟨value, hvalue⟩ := exists_lt_iInf_add
        (fun value : M.Carrier (domain 0) ↦
          body.realize M (Fin.cons value tailAssignment))
        (ε / 2) hhalf
      let assignment : M.Assignment domain :=
        fun i ↦ Fin.cases value (fun j ↦ tailAssignment j) i
      refine ⟨assignment, ?_⟩
      have heval : body.realize M (Fin.cons value tailAssignment) =
          formula.realize M assignment := by
        simp only [body, Formula.realize_substitute]
        apply congrArg (formula.realize M)
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      change (body.realize M (Fin.cons value tailAssignment) : ℝ) < _ at hvalue
      change ((↑(⨅ j : M.Carrier (domain 0),
        body.realize M (Fin.cons j tailAssignment)) : ℝ) < _) at htail
      rw [← heval]
      change (body.realize M (Fin.cons value tailAssignment) : ℝ) <
        ((quantified.iInfAll tail).sentenceValue M : ℝ) + ε
      linarith

end Formula

end

end ContinuousLogic
