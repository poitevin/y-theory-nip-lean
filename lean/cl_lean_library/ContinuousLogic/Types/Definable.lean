import ContinuousLogic.Types.QuantifierFree
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Formula density and definable predicates on type spaces

Arbitrary finite families of parameterized formulas may use heterogeneous
internal variable contexts.  This module first enumerates all of those typed
occurrences, transports the formulas to one common context, and proves the
exact semantic law for applying a finitary connective.

The second layer proves a bounded lattice Stone--Weierstrass theorem.  Since
formula evaluations take values in `[0,1]`, they do not themselves form a real
algebra.  Instead, real affine transforms are clamped to the truth-value
interval; the preimage of the uniform closure under clamping is a strongly
separating real sublattice.  This yields uniform formula approximation for
complete type spaces, arbitrary satisfiable theory type spaces, and their
quantifier-free images without adding an external density hypothesis.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x z

private theorem subst_symm_subst {A : Sort u} {first second : A}
    (motive : A → Sort v) (h : first = second) (value : motive second) :
    h ▸ (h.symm ▸ value) = value := by
  cases h
  rfl

private theorem dependent_map_subst {A : Sort u} {first second : A}
    {First : A → Sort v} {Second : A → Sort w}
    (map : ∀ a, First a → Second a) (h : first = second)
    (value : First second) :
    map first (h.symm ▸ value) = h.symm ▸ map second value := by
  cases h
  rfl

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity count : ℕ} {domain : Context L arity}

/-- One variable occurrence in a finite family of parameterized formulas. -/
abbrev FiniteOccurrence
    (formulas : Fin count → ParameterizedFormula L Parameters domain) :=
  Σ i, Fin (formulas i).formulaArity

/-- Enumerate the variables of a finite family of parameterized formulas. -/
def occurrenceEquiv
    (formulas : Fin count → ParameterizedFormula L Parameters domain) :
    FiniteOccurrence formulas ≃ Fin (Fintype.card (FiniteOccurrence formulas)) :=
  Fintype.equivFin _

/-- A common context with one variable for every occurrence in the family. -/
def connectiveDomain
    (formulas : Fin count → ParameterizedFormula L Parameters domain) :
    Context L (Fintype.card (FiniteOccurrence formulas)) :=
  fun index ↦
    let occurrence := (occurrenceEquiv formulas).symm index
    (formulas occurrence.1).formulaDomain occurrence.2

theorem connectiveDomain_equiv_apply
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (occurrence : FiniteOccurrence formulas) :
    connectiveDomain formulas ((occurrenceEquiv formulas) occurrence) =
      (formulas occurrence.1).formulaDomain occurrence.2 := by
  change (formulas
    (((occurrenceEquiv formulas).symm
      ((occurrenceEquiv formulas) occurrence)).1)).formulaDomain
    (((occurrenceEquiv formulas).symm
      ((occurrenceEquiv formulas) occurrence)).2) = _
  rw [(occurrenceEquiv formulas).symm_apply_apply occurrence]

/-- The common-context variable corresponding to one family occurrence. -/
def connectiveVariable
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (i : Fin count) (j : Fin (formulas i).formulaArity) :
    Context.Variable (connectiveDomain formulas)
      ((formulas i).formulaDomain j) := by
  let occurrence : FiniteOccurrence formulas := ⟨i, j⟩
  let index := occurrenceEquiv formulas occurrence
  have hsort := connectiveDomain_equiv_apply formulas occurrence
  exact hsort ▸ Context.Variable.ofIndex index

/-- The original typed source attached to one family occurrence. -/
def occurrenceSource
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (occurrence : FiniteOccurrence formulas) :
    TupleVariableSource domain Parameters
      ((formulas occurrence.1).formulaDomain occurrence.2) :=
  (formulas occurrence.1).source occurrence.2

/-- Transport an occurrence source to its enumerated common-context index. -/
def connectiveOccurrenceSource
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (occurrence : FiniteOccurrence formulas) :
    TupleVariableSource domain Parameters
      (connectiveDomain formulas ((occurrenceEquiv formulas) occurrence)) :=
  (connectiveDomain_equiv_apply formulas occurrence).symm ▸
    occurrenceSource formulas occurrence

/-- The source attached to one variable of the common connective context. -/
def connectiveSource
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    : Assignment (fun sort ↦ TupleVariableSource domain Parameters sort)
        (connectiveDomain formulas) :=
  Equiv.piCongrLeft
    (fun index ↦ TupleVariableSource domain Parameters
      (connectiveDomain formulas index))
    (occurrenceEquiv formulas)
    (connectiveOccurrenceSource formulas)

/-- Rename one member of the family into the common connective context. -/
def connectiveSubstitution
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (i : Fin count) :
    Term.Substitution (formulas i).formulaDomain
      (connectiveDomain formulas) :=
  fun {sort} var ↦ by
    cases var with
    | ofIndex j => exact .variable (connectiveVariable formulas i j)

/-- Apply a semantic connective to an arbitrary finite family of
parameterized formulas, first placing their heterogeneous variables in one
common typed context. -/
def applyConnective (gate : Connective count)
    (formulas : Fin count → ParameterizedFormula L Parameters domain) :
    ParameterizedFormula L Parameters domain where
  formulaArity := Fintype.card (FiniteOccurrence formulas)
  formulaDomain := connectiveDomain formulas
  source := connectiveSource formulas
  formula := .connective gate fun i ↦
    (formulas i).formula.substitute (connectiveSubstitution formulas i)

theorem lookup_connectiveVariable_sourceAssignment
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) (i : Fin count)
    (j : Fin (formulas i).formulaArity) :
    Context.Variable.lookup
        (fun index ↦ (connectiveSource formulas index).value M parameter tuple)
        (connectiveVariable formulas i j) =
      (formulas i).assignment M parameter tuple j := by
  let occurrence : FiniteOccurrence formulas := ⟨i, j⟩
  let index := occurrenceEquiv formulas occurrence
  have hsort := connectiveDomain_equiv_apply formulas occurrence
  have hvar : connectiveVariable formulas i j =
      hsort ▸ Context.Variable.ofIndex
        (L := L) (Γ := connectiveDomain formulas) index := by
    unfold connectiveVariable
    rfl
  rw [hvar, Context.Variable.lookup_castSort]
  change hsort ▸
      (connectiveSource formulas index).value M parameter tuple = _
  have hsource : connectiveSource formulas index =
      connectiveOccurrenceSource formulas occurrence := by
    exact Equiv.piCongrLeft_apply_apply
      (fun index ↦ TupleVariableSource domain Parameters
        (connectiveDomain formulas index))
      (occurrenceEquiv formulas)
      (connectiveOccurrenceSource formulas) occurrence
  rw [hsource]
  unfold connectiveOccurrenceSource occurrenceSource assignment
  generalize_proofs hback
  rw [show hback = hsort.symm from Subsingleton.elim _ _]
  rw [dependent_map_subst
    (map := fun sort source ↦ source.value M parameter tuple)
    (h := hsort)
    (value := (formulas occurrence.1).source occurrence.2)]
  exact subst_symm_subst (fun sort ↦ M.Carrier sort) hsort _

@[simp]
theorem value_applyConnective
    (gate : Connective count)
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (applyConnective gate formulas).value M parameter tuple =
      gate fun i ↦ (formulas i).value M parameter tuple := by
  unfold value
  simp only [applyConnective, Formula.realize, Formula.realize_substitute]
  apply congrArg gate
  funext i
  apply congrArg ((formulas i).formula.realize M)
  funext j
  simp only [connectiveSubstitution, Term.realize_variable]
  unfold assignment
  change Context.Variable.lookup
      (fun index ↦ (connectiveSource formulas index).value M parameter tuple)
      (connectiveVariable formulas i j) = _
  exact lookup_connectiveVariable_sourceAssignment formulas M parameter tuple i j

end ParameterizedFormula

namespace Formula.IsQuantifierFree

/-- Substitution does not introduce quantifiers. -/
theorem substitute {L : Signature.{u, v, w}} {n m : ℕ}
    {domain : Context L n} {otherDomain : Context L m}
    {formula : Formula L domain} (hformula : formula.IsQuantifierFree)
    (substitution : Term.Substitution domain otherDomain) :
    (formula.substitute substitution).IsQuantifierFree := by
  induction hformula generalizing m with
  | distance left right => exact .distance _ _
  | predicate symbol arguments => exact .predicate _ _
  | constant value =>
      exact Formula.IsQuantifierFree.constant (L := L)
        (Γ := otherDomain) value
  | connective gate children hchildren induction =>
      exact .connective gate _ fun i ↦ induction i substitution

end Formula.IsQuantifierFree

namespace Connective

/-- Pointwise minimum of two truth values. -/
noncomputable def binaryMin : Connective 2 :=
  ofContinuous (fun values ↦ values 0 ⊓ values 1)
    ((continuous_apply 0).min (continuous_apply 1))

/-- Pointwise maximum of two truth values. -/
noncomputable def binaryMax : Connective 2 :=
  ofContinuous (fun values ↦ values 0 ⊔ values 1)
    ((continuous_apply 0).max (continuous_apply 1))

/-- Clamp one real affine transform of a truth-value input back to `[0,1]`. -/
noncomputable def clampedAffine (bias slope : ℝ) : Connective 1 :=
  ofContinuous
    (fun values ↦ Set.projIcc 0 1 zero_le_one
      (bias + slope * (values 0 : ℝ)))
    (continuous_projIcc.comp
      (continuous_const.add
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0)))))

@[simp] theorem binaryMin_apply (values : Fin 2 → TruthValue) :
    binaryMin values = values 0 ⊓ values 1 := rfl

@[simp] theorem binaryMax_apply (values : Fin 2 → TruthValue) :
    binaryMax values = values 0 ⊔ values 1 := rfl

@[simp] theorem clampedAffine_apply (bias slope : ℝ)
    (values : Fin 1 → TruthValue) :
    clampedAffine bias slope values =
      Set.projIcc 0 1 zero_le_one (bias + slope * (values 0 : ℝ)) := rfl

end Connective

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity count : ℕ} {domain : Context L arity}

/-- Applying a connective to qf parameterized formulas stays qf. -/
theorem applyConnective_isQuantifierFree (gate : Connective count)
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (hformulas : ∀ i, (formulas i).formula.IsQuantifierFree) :
    (applyConnective gate formulas).formula.IsQuantifierFree := by
  apply Formula.IsQuantifierFree.connective
  intro i
  exact (hformulas i).substitute (connectiveSubstitution formulas i)

/-- A constant parameterized formula in any object context. -/
def constant (value : TruthValue) :
    ParameterizedFormula L Parameters domain where
  formulaArity := 0
  formulaDomain := Context.empty L
  source := fun i ↦ Fin.elim0 i
  formula := .constant value

/-- The pointwise minimum of two parameterized formulas. -/
def binaryMin
    (first second : ParameterizedFormula L Parameters domain) :
    ParameterizedFormula L Parameters domain :=
  applyConnective Connective.binaryMin ![first, second]

/-- The pointwise maximum of two parameterized formulas. -/
def binaryMax
    (first second : ParameterizedFormula L Parameters domain) :
    ParameterizedFormula L Parameters domain :=
  applyConnective Connective.binaryMax ![first, second]

/-- Clamp an affine transform of one parameterized formula. -/
def clampedAffine (formula : ParameterizedFormula L Parameters domain)
    (bias slope : ℝ) : ParameterizedFormula L Parameters domain :=
  applyConnective (Connective.clampedAffine bias slope) (fun _ ↦ formula)

@[simp] theorem value_constant (value : TruthValue)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (constant (domain := domain) value).value M parameter tuple = value := rfl

@[simp] theorem value_binaryMin
    (first second : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (binaryMin first second).value M parameter tuple =
      first.value M parameter tuple ⊓ second.value M parameter tuple := by
  simp [binaryMin]

@[simp] theorem value_binaryMax
    (first second : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (binaryMax first second).value M parameter tuple =
      first.value M parameter tuple ⊔ second.value M parameter tuple := by
  simp [binaryMax]

@[simp] theorem value_clampedAffine
    (formula : ParameterizedFormula L Parameters domain) (bias slope : ℝ)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (formula.clampedAffine bias slope).value M parameter tuple =
      Set.projIcc 0 1 zero_le_one
        (bias + slope * (formula.value M parameter tuple : ℝ)) := by
  simp [clampedAffine]

theorem constant_isQuantifierFree (value : TruthValue) :
    ((constant (L := L) (Parameters := Parameters)
      (domain := domain) value).formula).IsQuantifierFree :=
  by
    change (Formula.constant value : Formula L (Context.empty L)).IsQuantifierFree
    exact @Formula.IsQuantifierFree.constant L 0 (Context.empty L)
      0 (Context.empty L) value

theorem binaryMin_isQuantifierFree
    {first second : ParameterizedFormula L Parameters domain}
    (hfirst : first.formula.IsQuantifierFree)
    (hsecond : second.formula.IsQuantifierFree) :
    (binaryMin first second).formula.IsQuantifierFree := by
  apply applyConnective_isQuantifierFree
  intro i
  fin_cases i
  · exact hfirst
  · exact hsecond

theorem binaryMax_isQuantifierFree
    {first second : ParameterizedFormula L Parameters domain}
    (hfirst : first.formula.IsQuantifierFree)
    (hsecond : second.formula.IsQuantifierFree) :
    (binaryMax first second).formula.IsQuantifierFree := by
  apply applyConnective_isQuantifierFree
  intro i
  fin_cases i
  · exact hfirst
  · exact hsecond

theorem clampedAffine_isQuantifierFree
    {formula : ParameterizedFormula L Parameters domain}
    (hformula : formula.formula.IsQuantifierFree) (bias slope : ℝ) :
    (formula.clampedAffine bias slope).formula.IsQuantifierFree := by
  apply applyConnective_isQuantifierFree
  intro i
  exact hformula

end ParameterizedFormula

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Coerce a truth value to a real number as a continuous map. -/
def truthValueCoe : C(TruthValue, ℝ) :=
  ⟨fun value ↦ (value : ℝ), continuous_subtype_val⟩

/-- Coerce a continuous truth-value predicate to a real-valued map. -/
def realOfTruthValue (predicate : C(X, TruthValue)) : C(X, ℝ) :=
  truthValueCoe.comp predicate

@[simp] theorem realOfTruthValue_apply (predicate : C(X, TruthValue))
    (point : X) : realOfTruthValue predicate point = (predicate point : ℝ) := rfl

/-- Clamp a continuous real-valued function pointwise to `[0,1]`. -/
def clampUnit : C(C(X, ℝ), C(X, ℝ)) where
  toFun function := truthValueCoe.comp
    (ContinuousMap.projIccCM.comp function)
  continuous_toFun :=
    (ContinuousMap.continuous_postcomp truthValueCoe).comp
      (ContinuousMap.continuous_postcomp ContinuousMap.projIccCM)

@[simp] theorem clampUnit_apply (function : C(X, ℝ)) (point : X) :
    clampUnit function point =
      (Set.projIcc 0 1 zero_le_one (function point) : ℝ) := rfl

theorem clampUnit_inf (first second : C(X, ℝ)) :
    clampUnit (first ⊓ second) = clampUnit first ⊓ clampUnit second := by
  ext point
  exact congrArg Subtype.val
    (Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).map_min

theorem clampUnit_sup (first second : C(X, ℝ)) :
    clampUnit (first ⊔ second) = clampUnit first ⊔ clampUnit second := by
  ext point
  exact congrArg Subtype.val
    (Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).map_max

/-- A real constant bundled as a continuous function. -/
def realConstant (value : ℝ) : C(X, ℝ) :=
  value • (1 : C(X, ℝ))

/-- An affine transform of a continuous real-valued function. -/
def realAffine (function : C(X, ℝ)) (bias slope : ℝ) : C(X, ℝ) :=
  bias • (1 : C(X, ℝ)) + slope • function

@[simp] theorem realConstant_apply (value : ℝ) (point : X) :
    realConstant value point = value := by simp [realConstant]

@[simp] theorem realAffine_apply (function : C(X, ℝ))
    (bias slope : ℝ) (point : X) :
    realAffine function bias slope point = bias + slope * function point := by
  simp [realAffine]

theorem clampUnit_realConstant (value : ℝ) :
    clampUnit (realConstant (X := X) value) =
      realConstant (X := X)
        (Set.projIcc 0 1 zero_le_one value : ℝ) := by
  ext point
  simp

theorem clampUnit_eq_self (function : C(X, ℝ))
    (hfunction : ∀ point, function point ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit function = function := by
  ext point
  simp only [clampUnit_apply]
  rw [Set.projIcc_of_mem zero_le_one (hfunction point)]

/-- Pointwise minimum is Lipschitz for the uniform metric on continuous maps.
-/
theorem lipschitzWith_inf [CompactSpace X] [Nonempty X] :
    LipschitzWith 1
      (fun pair : C(X, ℝ) × C(X, ℝ) ↦ pair.1 ⊓ pair.2) := by
  apply LipschitzWith.mk_one
  intro first second
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro point
  rw [Real.dist_eq, Prod.dist_eq]
  exact (abs_min_sub_min_le_max
    (first.1 point) (first.2 point)
    (second.1 point) (second.2 point)).trans
      (max_le_max
        (by simpa [Real.dist_eq] using
          (ContinuousMap.dist_apply_le_dist
            (f := first.1) (g := second.1) point))
        (by simpa [Real.dist_eq] using
          (ContinuousMap.dist_apply_le_dist
            (f := first.2) (g := second.2) point)))

/-- Pointwise maximum is Lipschitz for the uniform metric on continuous maps.
-/
theorem lipschitzWith_sup [CompactSpace X] [Nonempty X] :
    LipschitzWith 1
      (fun pair : C(X, ℝ) × C(X, ℝ) ↦ pair.1 ⊔ pair.2) := by
  apply LipschitzWith.mk_one
  intro first second
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro point
  rw [Real.dist_eq, Prod.dist_eq]
  exact (abs_max_sub_max_le_max
    (first.1 point) (first.2 point)
    (second.1 point) (second.2 point)).trans
      (max_le_max
        (by simpa [Real.dist_eq] using
          (ContinuousMap.dist_apply_le_dist
            (f := first.1) (g := second.1) point))
        (by simpa [Real.dist_eq] using
          (ContinuousMap.dist_apply_le_dist
            (f := first.2) (g := second.2) point)))

end ContinuousMap

/-- A clamped Stone--Weierstrass criterion: a truth-value-valued lattice that
separates points and is closed under clamped affine transforms is dense among
all continuous truth-value-valued functions. -/
theorem continuous_truthValue_mem_closure_of_lattice
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (family : Set C(X, ℝ))
    (constant_mem : ∀ value : ℝ,
      ContinuousMap.realConstant (X := X)
          (Set.projIcc 0 1 zero_le_one value : ℝ) ∈ closure family)
    (affine_mem : ∀ function ∈ family, ∀ bias slope : ℝ,
      ContinuousMap.clampUnit
          (ContinuousMap.realAffine function bias slope) ∈ closure family)
    (inf_mem : ∀ first ∈ family, ∀ second ∈ family,
      first ⊓ second ∈ family)
    (sup_mem : ∀ first ∈ family, ∀ second ∈ family,
      first ⊔ second ∈ family)
    (separates : ∀ first second : X, first ≠ second →
      ∃ function ∈ family, function first ≠ function second)
    (target : C(X, ℝ))
    (htarget : ∀ point, target point ∈ Set.Icc (0 : ℝ) 1) :
    target ∈ closure family := by
  let lattice : Set C(X, ℝ) :=
    {function | ContinuousMap.clampUnit function ∈ closure family}
  have closure_inf {first second : C(X, ℝ)}
      (hfirst : first ∈ closure family) (hsecond : second ∈ closure family) :
      first ⊓ second ∈ closure family := by
    refine map_mem_closure₂
      (f := fun first second ↦ first ⊓ second)
      ContinuousMap.lipschitzWith_inf.continuous hfirst hsecond ?_
    intro first hfirst second hsecond
    exact inf_mem first hfirst second hsecond
  have closure_sup {first second : C(X, ℝ)}
      (hfirst : first ∈ closure family) (hsecond : second ∈ closure family) :
      first ⊔ second ∈ closure family := by
    refine map_mem_closure₂
      (f := fun first second ↦ first ⊔ second)
      ContinuousMap.lipschitzWith_sup.continuous hfirst hsecond ?_
    intro first hfirst second hsecond
    exact sup_mem first hfirst second hsecond
  have lattice_nonempty : lattice.Nonempty := by
    refine ⟨ContinuousMap.realConstant (X := X) 0, ?_⟩
    change ContinuousMap.clampUnit
        (ContinuousMap.realConstant (X := X) 0) ∈ closure family
    rw [ContinuousMap.clampUnit_realConstant]
    exact constant_mem 0
  have lattice_inf : ∀ first ∈ lattice, ∀ second ∈ lattice,
      first ⊓ second ∈ lattice := by
    intro first hfirst second hsecond
    change ContinuousMap.clampUnit (first ⊓ second) ∈ closure family
    rw [ContinuousMap.clampUnit_inf]
    exact closure_inf hfirst hsecond
  have lattice_sup : ∀ first ∈ lattice, ∀ second ∈ lattice,
      first ⊔ second ∈ lattice := by
    intro first hfirst second hsecond
    change ContinuousMap.clampUnit (first ⊔ second) ∈ closure family
    rw [ContinuousMap.clampUnit_sup]
    exact closure_sup hfirst hsecond
  have lattice_separates : lattice.SeparatesPointsStrongly := by
    intro values first second
    by_cases hsame : first = second
    · subst second
      refine ⟨ContinuousMap.realConstant (X := X) (values first), ?_, ?_, ?_⟩
      · change ContinuousMap.clampUnit
            (ContinuousMap.realConstant (X := X) (values first)) ∈
            closure family
        rw [ContinuousMap.clampUnit_realConstant]
        exact constant_mem (values first)
      · simp
      · simp
    · obtain ⟨coordinate, hcoordinate, hne⟩ := separates first second hsame
      have hdenominator : coordinate second - coordinate first ≠ 0 :=
        sub_ne_zero.mpr hne.symm
      let slope := (values second - values first) /
        (coordinate second - coordinate first)
      let bias := values first - slope * coordinate first
      refine ⟨ContinuousMap.realAffine coordinate bias slope,
        affine_mem coordinate hcoordinate bias slope, ?_, ?_⟩
      · simp [bias]
      · simp only [ContinuousMap.realAffine_apply]
        dsimp [bias, slope]
        field_simp [hdenominator]
        ring
  have hdense := ContinuousMap.sublattice_closure_eq_top lattice
    lattice_nonempty lattice_inf lattice_sup lattice_separates
  have htargetL : target ∈ closure lattice := by
    rw [hdense]
    exact Set.mem_univ target
  have hclamped : ContinuousMap.clampUnit target ∈ closure (closure family) :=
    map_mem_closure ContinuousMap.clampUnit.continuous htargetL
      (fun function hfunction ↦ hfunction)
  rw [isClosed_closure.closure_eq] at hclamped
  rw [ContinuousMap.clampUnit_eq_self target htarget] at hclamped
  exact hclamped

/-- Formula evaluations are uniformly dense once the profile space has the
expected semantic laws for constants and finitary connectives and its formula
coordinates separate points. -/
theorem continuous_truthValue_mem_closure_formulaEvaluations
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {arity : ℕ} {domain : Context L arity}
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (evaluation : ParameterizedFormula L Parameters domain → C(X, TruthValue))
    (evaluation_constant : ∀ value point,
      evaluation (ParameterizedFormula.constant
        (L := L) (Parameters := Parameters) (domain := domain) value) point =
        value)
    (evaluation_applyConnective : ∀ {count : ℕ} (gate : Connective count)
      (formulas : Fin count → ParameterizedFormula L Parameters domain)
      (point : X),
      evaluation (ParameterizedFormula.applyConnective gate formulas) point =
        gate (fun i ↦ evaluation (formulas i) point))
    (separates : ∀ first second : X, first ≠ second →
      ∃ formula, evaluation formula first ≠ evaluation formula second)
    (target : C(X, TruthValue)) :
    ContinuousMap.realOfTruthValue target ∈
      closure (Set.range fun formula ↦
        ContinuousMap.realOfTruthValue (evaluation formula)) := by
  let family : Set C(X, ℝ) := Set.range fun formula ↦
    ContinuousMap.realOfTruthValue (evaluation formula)
  apply continuous_truthValue_mem_closure_of_lattice family
  · intro value
    let truth : TruthValue := Set.projIcc 0 1 zero_le_one value
    apply subset_closure
    refine ⟨ParameterizedFormula.constant
      (L := L) (Parameters := Parameters) (domain := domain) truth, ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.realConstant_apply]
    exact congrArg Subtype.val (evaluation_constant truth point)
  · intro function hfunction bias slope
    obtain ⟨formula, rfl⟩ := hfunction
    apply subset_closure
    refine ⟨formula.clampedAffine bias slope, ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.clampUnit_apply, ContinuousMap.realAffine_apply]
    have h := evaluation_applyConnective
      (Connective.clampedAffine bias slope) (fun _ ↦ formula) point
    simpa only [ParameterizedFormula.clampedAffine] using
      congrArg Subtype.val h
  · intro first hfirst second hsecond
    obtain ⟨firstFormula, rfl⟩ := hfirst
    obtain ⟨secondFormula, rfl⟩ := hsecond
    refine ⟨firstFormula.binaryMin secondFormula, ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.inf_apply]
    have h := evaluation_applyConnective Connective.binaryMin
      ![firstFormula, secondFormula] point
    simpa only [ParameterizedFormula.binaryMin] using
      congrArg Subtype.val h
  · intro first hfirst second hsecond
    obtain ⟨firstFormula, rfl⟩ := hfirst
    obtain ⟨secondFormula, rfl⟩ := hsecond
    refine ⟨firstFormula.binaryMax secondFormula, ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.sup_apply]
    have h := evaluation_applyConnective Connective.binaryMax
      ![firstFormula, secondFormula] point
    simpa only [ParameterizedFormula.binaryMax] using
      congrArg Subtype.val h
  · intro first second hne
    obtain ⟨formula, hformula⟩ := separates first second hne
    refine ⟨ContinuousMap.realOfTruthValue (evaluation formula),
      ⟨formula, rfl⟩, ?_⟩
    exact fun h ↦ hformula (Subtype.ext h)
  · intro point
    exact (target point).2

/-- Coordinate-generic form of formula density, used by syntactic fragments
such as quantifier-free formulas. -/
theorem continuous_truthValue_mem_closure_coordinateEvaluations
    {Index : Type*} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (constantIndex : TruthValue → Index)
    (applyIndex : ∀ {count : ℕ}, Connective count → (Fin count → Index) →
      Index)
    (evaluation : Index → C(X, TruthValue))
    (evaluation_constant : ∀ value point,
      evaluation (constantIndex value) point = value)
    (evaluation_apply : ∀ {count : ℕ} (gate : Connective count)
      (indices : Fin count → Index) (point : X),
      evaluation (applyIndex gate indices) point =
        gate (fun i ↦ evaluation (indices i) point))
    (separates : ∀ first second : X, first ≠ second →
      ∃ index, evaluation index first ≠ evaluation index second)
    (target : C(X, TruthValue)) :
    ContinuousMap.realOfTruthValue target ∈
      closure (Set.range fun index ↦
        ContinuousMap.realOfTruthValue (evaluation index)) := by
  let family : Set C(X, ℝ) := Set.range fun index ↦
    ContinuousMap.realOfTruthValue (evaluation index)
  apply continuous_truthValue_mem_closure_of_lattice family
  · intro value
    let truth : TruthValue := Set.projIcc 0 1 zero_le_one value
    apply subset_closure
    refine ⟨constantIndex truth, ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.realConstant_apply]
    exact congrArg Subtype.val (evaluation_constant truth point)
  · intro function hfunction bias slope
    obtain ⟨index, rfl⟩ := hfunction
    apply subset_closure
    refine ⟨applyIndex (Connective.clampedAffine bias slope)
      (fun _ ↦ index), ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.clampUnit_apply, ContinuousMap.realAffine_apply]
    exact congrArg Subtype.val
      (evaluation_apply (Connective.clampedAffine bias slope)
        (fun _ ↦ index) point)
  · intro first hfirst second hsecond
    obtain ⟨firstIndex, rfl⟩ := hfirst
    obtain ⟨secondIndex, rfl⟩ := hsecond
    refine ⟨applyIndex Connective.binaryMin ![firstIndex, secondIndex], ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.inf_apply]
    exact congrArg Subtype.val
      (evaluation_apply Connective.binaryMin
        ![firstIndex, secondIndex] point)
  · intro first hfirst second hsecond
    obtain ⟨firstIndex, rfl⟩ := hfirst
    obtain ⟨secondIndex, rfl⟩ := hsecond
    refine ⟨applyIndex Connective.binaryMax ![firstIndex, secondIndex], ?_⟩
    ext point
    simp only [ContinuousMap.realOfTruthValue_apply,
      ContinuousMap.sup_apply]
    exact congrArg Subtype.val
      (evaluation_apply Connective.binaryMax
        ![firstIndex, secondIndex] point)
  · intro first second hne
    obtain ⟨index, hindex⟩ := separates first second hne
    refine ⟨ContinuousMap.realOfTruthValue (evaluation index),
      ⟨index, rfl⟩, ?_⟩
    exact fun h ↦ hindex (Subtype.ext h)
  · intro point
    exact (target point).2

/-- Closure membership gives an explicit uniform coordinate approximation. -/
theorem exists_coordinate_uniformly_close_of_mem_closure
    {Index : Type*} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (evaluation : Index → C(X, TruthValue))
    (target : C(X, TruthValue))
    (hclosure : ContinuousMap.realOfTruthValue target ∈
      closure (Set.range fun index ↦
        ContinuousMap.realOfTruthValue (evaluation index)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ index, ∀ point,
      |(evaluation index point : ℝ) - (target point : ℝ)| < ε := by
  obtain ⟨approximation, ⟨index, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp hclosure ε hε
  refine ⟨index, fun point ↦ ?_⟩
  have hpoint := ContinuousMap.dist_apply_le_dist
    (f := ContinuousMap.realOfTruthValue target)
    (g := ContinuousMap.realOfTruthValue (evaluation index)) point
  have := hpoint.trans_lt hdist
  simpa only [ContinuousMap.realOfTruthValue_apply, Real.dist_eq,
    abs_sub_comm] using this

/-- A truth-value predicate represented intrinsically as a member of the
uniform closure of a specified family of formula-coordinate evaluations.

This is the uniform-closure package used in the type-space representation of
BBHU Theorem 9.9.  Keeping the closure witness in the structure makes the
definition independent of a chosen approximating sequence. -/
structure FormulaDefinablePredicate (Index : Type*) (X : Type*)
    [TopologicalSpace X] [CompactSpace X]
    (evaluation : Index → C(X, TruthValue)) where
  toContinuousMap : C(X, TruthValue)
  mem_closure : ContinuousMap.realOfTruthValue toContinuousMap ∈
    closure (Set.range fun index ↦
      ContinuousMap.realOfTruthValue (evaluation index))

namespace FormulaDefinablePredicate

variable {Index : Type*} {X : Type*}
  [TopologicalSpace X] [CompactSpace X]
  {evaluation : Index → C(X, TruthValue)}

instance : CoeFun (FormulaDefinablePredicate Index X evaluation)
    (fun _ ↦ X → TruthValue) :=
  ⟨fun predicate ↦ predicate.toContinuousMap⟩

@[ext]
theorem ext {first second : FormulaDefinablePredicate Index X evaluation}
    (h : first.toContinuousMap = second.toContinuousMap) : first = second := by
  cases first
  cases second
  cases h
  rfl

@[simp]
theorem coe_apply (predicate : FormulaDefinablePredicate Index X evaluation)
    (point : X) :
    predicate.toContinuousMap point = predicate point :=
  rfl

/-- Every formula coordinate is a definable predicate. -/
def ofIndex (index : Index) : FormulaDefinablePredicate Index X evaluation where
  toContinuousMap := evaluation index
  mem_closure := subset_closure (Set.mem_range_self index)

@[simp]
theorem ofIndex_apply (index : Index) (point : X) :
    ofIndex (evaluation := evaluation) index point = evaluation index point :=
  rfl

/-- Apply a finitary semantic connective to definable predicates.  The proof
chooses simultaneous formula approximations to the finitely many inputs and
uses the connective's uniform continuity; it therefore does not assume a
global Stone--Weierstrass density theorem. -/
noncomputable def applyConnective [Nonempty X]
    (applyIndex : ∀ {count : ℕ}, Connective count →
      (Fin count → Index) → Index)
    (evaluation_apply : ∀ {count : ℕ} (gate : Connective count)
      (indices : Fin count → Index) (point : X),
      evaluation (applyIndex gate indices) point =
        gate (fun i ↦ evaluation (indices i) point))
    {count : ℕ} (gate : Connective count)
    (predicates : Fin count →
      FormulaDefinablePredicate Index X evaluation) :
    FormulaDefinablePredicate Index X evaluation := by
  let target : C(X, TruthValue) :=
    ⟨fun point ↦ gate (fun i ↦ predicates i point),
      gate.uniformContinuous.continuous.comp (by
        apply continuous_pi
        intro i
        exact (predicates i).toContinuousMap.continuous)⟩
  refine ⟨target, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hgate⟩ := gate.exists_coordinatewise_tolerance hε
  have hexists : ∀ i : Fin count, ∃ index : Index,
      dist (ContinuousMap.realOfTruthValue (evaluation index))
        (ContinuousMap.realOfTruthValue (predicates i).toContinuousMap) < δ := by
    intro i
    obtain ⟨approximation, ⟨index, rfl⟩, hclose⟩ :=
      Metric.mem_closure_iff.mp (predicates i).mem_closure δ hδ
    exact ⟨index, by simpa only [dist_comm] using hclose⟩
  choose indices hindices using hexists
  refine ⟨ContinuousMap.realOfTruthValue
      (evaluation (applyIndex gate indices)),
    ⟨applyIndex gate indices, rfl⟩, ?_⟩
  apply ContinuousMap.dist_lt_iff hε |>.2
  intro point
  simp only [ContinuousMap.realOfTruthValue_apply, target]
  have hevaluation := evaluation_apply gate indices point
  rw [hevaluation]
  rw [Real.dist_eq]
  apply hgate
  intro i
  have hpoint := ContinuousMap.dist_apply_le_dist
    (f := ContinuousMap.realOfTruthValue (evaluation (indices i)))
    (g := ContinuousMap.realOfTruthValue
      (predicates i).toContinuousMap) point
  have hlt := hpoint.trans_lt (hindices i)
  simpa only [ContinuousMap.realOfTruthValue_apply, Real.dist_eq,
    abs_sub_comm] using hlt

end FormulaDefinablePredicate

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- A formula coordinate bundled as a continuous truth-value predicate. -/
def formulaEvaluation
    (formula : ParameterizedFormula L Parameters domain) :
    C(CompleteTypeSpace M parameter domain, TruthValue) :=
  ⟨evaluation formula, continuous_evaluation formula⟩

/-- A definable predicate on a complete type space, represented by uniform
formula closure as in BBHU Definition 9.1 and Theorem 9.9. -/
abbrev DefinablePredicate := FormulaDefinablePredicate
  (ParameterizedFormula L Parameters domain)
  (CompleteTypeSpace M parameter domain)
  (formulaEvaluation (M := M) (parameter := parameter))

/-- A parameterized formula, regarded as a definable predicate on complete
types. -/
def definablePredicateOfFormula
    (formula : ParameterizedFormula L Parameters domain) :
    DefinablePredicate (domain := domain) (M := M) (parameter := parameter) :=
  FormulaDefinablePredicate.ofIndex formula

@[simp] theorem formulaEvaluation_apply
    (formula : ParameterizedFormula L Parameters domain)
    (type : CompleteTypeSpace M parameter domain) :
    formulaEvaluation formula type = type.1 formula := rfl

/-- Every complete profile respects constant-formula semantics. -/
theorem evaluation_constant (value : TruthValue)
    (type : CompleteTypeSpace M parameter domain) :
    formulaEvaluation (ParameterizedFormula.constant
      (L := L) (Parameters := Parameters) (domain := domain) value) type =
      value := by
  let formula := ParameterizedFormula.constant
    (L := L) (Parameters := Parameters) (domain := domain) value
  have heq : Set.EqOn
      (fun profile : CompleteTypeProfile L Parameters domain ↦ profile formula)
      (fun _ ↦ value)
      (Set.range (realizedCompleteTypeProfile M parameter)) := by
    rintro _ ⟨tuple, rfl⟩
    exact ParameterizedFormula.value_constant value M parameter tuple
  exact heq.closure (continuous_apply formula) continuous_const type.2

/-- Every complete profile respects finitary connective semantics. -/
theorem evaluation_applyConnective {count : ℕ} (gate : Connective count)
    (formulas : Fin count → ParameterizedFormula L Parameters domain)
    (type : CompleteTypeSpace M parameter domain) :
    formulaEvaluation (ParameterizedFormula.applyConnective gate formulas) type =
      gate (fun i ↦ formulaEvaluation (formulas i) type) := by
  let combined := ParameterizedFormula.applyConnective gate formulas
  let aggregate : CompleteTypeProfile L Parameters domain → TruthValue :=
    fun profile ↦ gate (fun i ↦ profile (formulas i))
  have haggregate : Continuous aggregate :=
    gate.uniformContinuous.continuous.comp (by
      apply continuous_pi
      intro i
      exact continuous_apply (formulas i))
  have heq : Set.EqOn
      (fun profile : CompleteTypeProfile L Parameters domain ↦ profile combined)
      aggregate
      (Set.range (realizedCompleteTypeProfile M parameter)) := by
    rintro _ ⟨tuple, rfl⟩
    exact ParameterizedFormula.value_applyConnective
      gate formulas M parameter tuple
  exact heq.closure (continuous_apply combined) haggregate type.2

/-- Formula coordinates separate complete types. -/
theorem exists_formula_separating
    (first second : CompleteTypeSpace M parameter domain)
    (hne : first ≠ second) :
    ∃ formula, formulaEvaluation formula first ≠
      formulaEvaluation formula second := by
  by_contra h
  push Not at h
  exact hne (CompleteTypeSpace.ext h)

/-- Every continuous truth-value predicate on a complete type space belongs
to the uniform closure of formula evaluations. -/
theorem continuousPredicate_mem_closure_formulaEvaluations
    (predicate : C(CompleteTypeSpace M parameter domain, TruthValue)) :
    ContinuousMap.realOfTruthValue predicate ∈
      closure (Set.range fun formula ↦
        ContinuousMap.realOfTruthValue
          (formulaEvaluation (M := M) (parameter := parameter) formula)) := by
  apply continuous_truthValue_mem_closure_formulaEvaluations
    (evaluation := formulaEvaluation (M := M) (parameter := parameter))
  · exact evaluation_constant
  · exact evaluation_applyConnective
  · exact exists_formula_separating

/-- The BBHU 9.9 correspondence in the direction needed by the library:
every continuous truth-value map on a complete type space has a canonical
definable-predicate package. -/
def definablePredicateOfContinuous
    (predicate : C(CompleteTypeSpace M parameter domain, TruthValue)) :
    DefinablePredicate (domain := domain) (M := M) (parameter := parameter) where
  toContinuousMap := predicate
  mem_closure := continuousPredicate_mem_closure_formulaEvaluations predicate

/-- Complete-type definable predicates are closed under every controlled
finitary semantic connective. -/
noncomputable def DefinablePredicate.applyConnective {count : ℕ}
    (gate : Connective count)
    (predicates : Fin count →
      DefinablePredicate (domain := domain) (M := M)
        (parameter := parameter)) :
    DefinablePredicate (domain := domain) (M := M) (parameter := parameter) :=
  FormulaDefinablePredicate.applyConnective
    (applyIndex := fun gate formulas ↦
      ParameterizedFormula.applyConnective gate formulas)
    (evaluation_apply := evaluation_applyConnective) gate predicates

/-- Every continuous predicate on a complete type space is uniformly
approximated by one parameterized formula to any positive error. -/
theorem exists_formula_uniformly_close
    (predicate : C(CompleteTypeSpace M parameter domain, TruthValue))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ formula : ParameterizedFormula L Parameters domain, ∀ type,
      |(formulaEvaluation formula type : ℝ) - (predicate type : ℝ)| < ε := by
  apply exists_coordinate_uniformly_close_of_mem_closure
    (evaluation := formulaEvaluation (M := M) (parameter := parameter))
    predicate (continuousPredicate_mem_closure_formulaEvaluations predicate) hε

end CompleteTypeSpace

namespace TheoryTypeSpace

variable {L : Signature.{u, v, w}} {theory : Theory L}
  {arity : ℕ} {domain : Context L arity}

/-- A parameter-free formula coordinate bundled as a continuous predicate on
an arbitrary-theory type space. -/
def formulaEvaluation
    (formula : ParameterizedFormula L (ParameterFreeNames L) domain) :
    C(TheoryTypeSpace.{u, v, w, x} theory domain, TruthValue) :=
  ⟨evaluation formula, continuous_evaluation formula⟩

@[simp] theorem formulaEvaluation_apply
    (formula : ParameterizedFormula L (ParameterFreeNames L) domain)
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    formulaEvaluation formula type = type.1 formula := rfl

/-- Arbitrary-theory profiles respect constant-formula semantics. -/
theorem evaluation_constant (value : TruthValue)
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    formulaEvaluation (ParameterizedFormula.constant
      (L := L) (Parameters := ParameterFreeNames L)
      (domain := domain) value) type = value := by
  let formula := ParameterizedFormula.constant
    (L := L) (Parameters := ParameterFreeNames L)
    (domain := domain) value
  have heq : Set.EqOn
      (fun profile : CompleteTypeProfile L (ParameterFreeNames L) domain ↦
        profile formula)
      (fun _ ↦ value)
      (Set.range (TheoryRealization.profile :
        TheoryRealization.{u, v, w, x} theory domain →
          CompleteTypeProfile L (ParameterFreeNames L) domain)) := by
    rintro _ ⟨realization, rfl⟩
    exact ParameterizedFormula.value_constant value realization.model
      (parameterFreeInterpretation realization.model) realization.tuple
  exact heq.closure (continuous_apply formula) continuous_const type.2

/-- Arbitrary-theory profiles respect finitary connective semantics. -/
theorem evaluation_applyConnective {count : ℕ} (gate : Connective count)
    (formulas : Fin count →
      ParameterizedFormula L (ParameterFreeNames L) domain)
    (type : TheoryTypeSpace.{u, v, w, x} theory domain) :
    formulaEvaluation (ParameterizedFormula.applyConnective gate formulas) type =
      gate (fun i ↦ formulaEvaluation (formulas i) type) := by
  let combined := ParameterizedFormula.applyConnective gate formulas
  let aggregate :
      CompleteTypeProfile L (ParameterFreeNames L) domain → TruthValue :=
    fun profile ↦ gate (fun i ↦ profile (formulas i))
  have haggregate : Continuous aggregate :=
    gate.uniformContinuous.continuous.comp (by
      apply continuous_pi
      intro i
      exact continuous_apply (formulas i))
  have heq : Set.EqOn
      (fun profile : CompleteTypeProfile L (ParameterFreeNames L) domain ↦
        profile combined)
      aggregate
      (Set.range (TheoryRealization.profile :
        TheoryRealization.{u, v, w, x} theory domain →
          CompleteTypeProfile L (ParameterFreeNames L) domain)) := by
    rintro _ ⟨realization, rfl⟩
    exact ParameterizedFormula.value_applyConnective gate formulas
      realization.model (parameterFreeInterpretation realization.model)
      realization.tuple
  exact heq.closure (continuous_apply combined) haggregate type.2

/-- Formula coordinates separate arbitrary-theory types. -/
theorem exists_formula_separating
    (first second : TheoryTypeSpace.{u, v, w, x} theory domain)
    (hne : first ≠ second) :
    ∃ formula, formulaEvaluation formula first ≠
      formulaEvaluation formula second := by
  by_contra h
  push Not at h
  apply hne
  apply Subtype.ext
  funext formula
  exact h formula

/-- Stone--Weierstrass formula density on a satisfiable arbitrary-theory type
space. -/
theorem continuousPredicate_mem_closure_formulaEvaluations
    (hsatisfiable : Theory.SatisfiableIn.{u, v, w, x} theory)
    (predicate : C(TheoryTypeSpace.{u, v, w, x} theory domain, TruthValue)) :
    ContinuousMap.realOfTruthValue predicate ∈
      closure (Set.range fun formula ↦
        ContinuousMap.realOfTruthValue
          (formulaEvaluation (theory := theory) formula)) := by
  letI : Nonempty (TheoryTypeSpace.{u, v, w, x} theory domain) :=
    nonempty_of_satisfiable hsatisfiable
  apply continuous_truthValue_mem_closure_formulaEvaluations
    (evaluation := formulaEvaluation (theory := theory))
  · exact evaluation_constant
  · exact evaluation_applyConnective
  · exact exists_formula_separating

/-- Every continuous predicate on a satisfiable arbitrary-theory type space
is uniformly approximated by one formula. -/
theorem exists_formula_uniformly_close
    (hsatisfiable : Theory.SatisfiableIn.{u, v, w, x} theory)
    (predicate : C(TheoryTypeSpace.{u, v, w, x} theory domain, TruthValue))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ formula : ParameterizedFormula L (ParameterFreeNames L) domain,
      ∀ type,
      |(formulaEvaluation formula type : ℝ) - (predicate type : ℝ)| < ε := by
  letI : Nonempty (TheoryTypeSpace.{u, v, w, x} theory domain) :=
    nonempty_of_satisfiable hsatisfiable
  apply exists_coordinate_uniformly_close_of_mem_closure
    (evaluation := formulaEvaluation (theory := theory)) predicate
    (continuousPredicate_mem_closure_formulaEvaluations hsatisfiable predicate) hε

end TheoryTypeSpace

namespace QuantifierFreeParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity count : ℕ} {domain : Context L arity}

/-- A constant qf parameterized formula. -/
def constant (value : TruthValue) :
    QuantifierFreeParameterizedFormula L Parameters domain :=
  ⟨ParameterizedFormula.constant value,
    ParameterizedFormula.constant_isQuantifierFree value⟩

/-- Apply a semantic connective to a finite family of qf parameterized
formulas. -/
def applyConnective (gate : Connective count)
    (formulas : Fin count →
      QuantifierFreeParameterizedFormula L Parameters domain) :
    QuantifierFreeParameterizedFormula L Parameters domain :=
  ⟨ParameterizedFormula.applyConnective gate (fun i ↦ (formulas i).1),
    ParameterizedFormula.applyConnective_isQuantifierFree gate
      (fun i ↦ (formulas i).1) (fun i ↦ (formulas i).2)⟩

end QuantifierFreeParameterizedFormula

namespace QuantifierFreeTheoryTypeSpace

variable {L : Signature.{u, v, w}} {theory : Theory L}
  {arity : ℕ} {domain : Context L arity}

/-- A qf formula coordinate bundled as a continuous truth-value predicate. -/
def formulaEvaluation
    (formula : QuantifierFreeParameterizedFormula L
      (ParameterFreeNames L) domain) :
    C(QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain, TruthValue) :=
  ⟨evaluation formula, continuous_evaluation formula⟩

@[simp] theorem formulaEvaluation_apply
    (formula : QuantifierFreeParameterizedFormula L
      (ParameterFreeNames L) domain)
    (type : QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :
    formulaEvaluation formula type = type.1 formula := rfl

/-- Qf theory profiles respect constant-formula semantics. -/
theorem evaluation_constant (value : TruthValue)
    (type : QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :
    formulaEvaluation (QuantifierFreeParameterizedFormula.constant
      (L := L) (Parameters := ParameterFreeNames L)
      (domain := domain) value) type = value := by
  obtain ⟨fullType, hfullType⟩ := type.2
  change type.1 _ = value
  rw [← hfullType]
  exact TheoryTypeSpace.evaluation_constant value fullType

/-- Qf theory profiles respect finitary connective semantics. -/
theorem evaluation_applyConnective {count : ℕ} (gate : Connective count)
    (formulas : Fin count → QuantifierFreeParameterizedFormula L
      (ParameterFreeNames L) domain)
    (type : QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :
    formulaEvaluation
        (QuantifierFreeParameterizedFormula.applyConnective gate formulas) type =
      gate (fun i ↦ formulaEvaluation (formulas i) type) := by
  obtain ⟨fullType, hfullType⟩ := type.2
  change type.1 _ = gate (fun i ↦ type.1 (formulas i))
  rw [← hfullType]
  exact TheoryTypeSpace.evaluation_applyConnective gate
    (fun i ↦ (formulas i).1) fullType

/-- Qf formula coordinates separate qf theory types. -/
theorem exists_formula_separating
    (first second : QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain)
    (hne : first ≠ second) :
    ∃ formula, formulaEvaluation formula first ≠
      formulaEvaluation formula second := by
  by_contra h
  push Not at h
  apply hne
  apply Subtype.ext
  funext formula
  exact h formula

/-- Stone--Weierstrass qf formula density on a satisfiable arbitrary-theory
type space. -/
theorem continuousPredicate_mem_closure_formulaEvaluations
    (hsatisfiable : Theory.SatisfiableIn.{u, v, w, x} theory)
    (predicate : C(
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain, TruthValue)) :
    ContinuousMap.realOfTruthValue predicate ∈
      closure (Set.range fun formula ↦
        ContinuousMap.realOfTruthValue
          (formulaEvaluation (theory := theory) formula)) := by
  letI : Nonempty
      (QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :=
    Nonempty.map ofFullType (TheoryTypeSpace.nonempty_of_satisfiable hsatisfiable)
  apply continuous_truthValue_mem_closure_coordinateEvaluations
    (constantIndex := QuantifierFreeParameterizedFormula.constant)
    (applyIndex := fun gate formulas ↦
      QuantifierFreeParameterizedFormula.applyConnective gate formulas)
    (evaluation := formulaEvaluation (theory := theory))
  · exact evaluation_constant
  · exact evaluation_applyConnective
  · exact exists_formula_separating

/-- Every continuous predicate on a satisfiable qf theory type space is
uniformly approximated by one qf formula. -/
theorem exists_formula_uniformly_close
    (hsatisfiable : Theory.SatisfiableIn.{u, v, w, x} theory)
    (predicate : C(
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain, TruthValue))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ formula : QuantifierFreeParameterizedFormula L
        (ParameterFreeNames L) domain, ∀ type,
      |(formulaEvaluation formula type : ℝ) - (predicate type : ℝ)| < ε := by
  letI : Nonempty
      (QuantifierFreeTheoryTypeSpace.{u, v, w, x} theory domain) :=
    Nonempty.map ofFullType (TheoryTypeSpace.nonempty_of_satisfiable hsatisfiable)
  apply exists_coordinate_uniformly_close_of_mem_closure
    (evaluation := formulaEvaluation (theory := theory)) predicate
    (continuousPredicate_mem_closure_formulaEvaluations hsatisfiable predicate) hε

end QuantifierFreeTheoryTypeSpace

end

end ContinuousLogic
