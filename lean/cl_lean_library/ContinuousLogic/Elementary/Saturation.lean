import ContinuousLogic.Compactness
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Partial types, saturation, and enlargements

This file formalizes the reusable definitions surrounding BBHU Definition 7.5
and Definition 7.8.  Parameterized conditions remember, for every variable of
their underlying base-language formula, whether it is supplied by the object
tuple or by a named parameter.  That representation makes transport across an
elementary embedding immediate and avoids a premature dependency on general
language translations.

The file also isolates the countable approximation-to-exact-realization move
used in `axioms`.  Existence of enlargements is proved in the sibling module
`ContinuousLogic.Elementary.Enlargement`; existence of arbitrary
`kappa`-saturated elementary extensions remains the final part of CL-15.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y z

open Cardinal

/-- A rational closed condition on a formula with free variables. -/
inductive FormulaCondition (L : Signature.{u, v, w}) {arity : ℕ}
    (domain : Context L arity) : Type (max u v w) where
  | upper (formula : Formula L domain) (threshold : RationalTruthValue)
  | lower (formula : Formula L domain) (threshold : RationalTruthValue)

namespace FormulaCondition

/-- Satisfaction of a formula condition at one assignment. -/
def SatisfiedBy {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (condition : FormulaCondition L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) : Prop :=
  match condition with
  | .upper formula threshold =>
      (formula.realize M assignment : ℝ) ≤ ((threshold : ℚ) : ℝ)
  | .lower formula threshold =>
      ((threshold : ℚ) : ℝ) ≤ (formula.realize M assignment : ℝ)

/-- Exact truth of a formula at an assignment. -/
def exact {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (formula : Formula L domain) :
    FormulaCondition L domain :=
  .upper formula rationalTrueValue

@[simp]
theorem exact_satisfiedBy_iff {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain) :
    (exact formula).SatisfiedBy M assignment ↔
      formula.realize M assignment = trueValue := by
  simp only [exact, SatisfiedBy, rationalTrueValue_coe, Rat.cast_zero]
  change (formula.realize M assignment : ℝ) ≤ 0 ↔ _
  constructor
  · intro h
    apply Subtype.ext
    exact le_antisymm h (formula.realize M assignment).property.1
  · intro h
    rw [h]
    exact le_rfl

/-- The rational error `1 / (n + 1)` as a truth-value threshold. -/
def reciprocalThreshold (n : ℕ) : RationalTruthValue :=
  ⟨(1 : ℚ) / (n + 1), by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℚ) < n + 1)]
      norm_num⟩

/-- The approximation condition `formula ≤ 1 / (n + 1)`. -/
def upperReciprocal {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (formula : Formula L domain) (n : ℕ) :
    FormulaCondition L domain :=
  .upper formula (reciprocalThreshold n)

/-- Satisfying every reciprocal upper approximation forces exact truth. -/
theorem exact_satisfiedBy_of_forall_upperReciprocal
    {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (formula : Formula L domain)
    (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment domain)
    (happrox : ∀ n, (upperReciprocal formula n).SatisfiedBy M assignment) :
    (exact formula).SatisfiedBy M assignment := by
  rw [exact_satisfiedBy_iff]
  apply Subtype.ext
  apply le_antisymm
  · by_contra hnot
    have hpos : 0 < (formula.realize M assignment : ℝ) :=
      lt_of_not_ge hnot
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hle := happrox n
    simp only [upperReciprocal, SatisfiedBy, reciprocalThreshold] at hle
    norm_num at hle
    exact (not_le_of_gt hn) (by simpa [one_div] using hle)
  · exact (formula.realize M assignment).property.1

/-- Later reciprocal indices impose stronger upper conditions. -/
theorem upperReciprocal_satisfiedBy_of_le
    {L : Signature.{u, v, w}} {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain) (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment domain) {smaller larger : ℕ}
    (hindex : smaller ≤ larger)
    (hsatisfied : (upperReciprocal formula larger).SatisfiedBy M assignment) :
    (upperReciprocal formula smaller).SatisfiedBy M assignment := by
  simp only [upperReciprocal, SatisfiedBy, reciprocalThreshold] at hsatisfied ⊢
  apply hsatisfied.trans
  norm_cast
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hindex)

/-- Close a free-variable condition by a tuple of newly adjoined names. -/
def closeWithConstants {L : Signature.{u, v, w}}
    {Names : L.SortType → Type z} {arity : ℕ} {domain : Context L arity}
    (condition : FormulaCondition L domain) (names : Assignment Names domain) :
    ClosedCondition (L.withConstants Names) :=
  match condition with
  | .upper formula threshold => .upper (formula.closeWithConstants names) threshold
  | .lower formula threshold => .lower (formula.closeWithConstants names) threshold

@[simp]
theorem satisfiedBy_closeWithConstants {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {Names : L.SortType → Type z}
    (interpret : ∀ sort, Names sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (condition : FormulaCondition L domain) (names : Assignment Names domain) :
    (condition.closeWithConstants names).SatisfiedBy (M.withConstants interpret) ↔
      condition.SatisfiedBy M (fun i ↦ interpret (domain i) (names i)) := by
  cases condition <;>
    simp only [closeWithConstants, ClosedCondition.SatisfiedBy, SatisfiedBy,
      Formula.sentenceValue_closeWithConstants]

end FormulaCondition

/-- A typed source for one formula variable: either a coordinate of the
object tuple or one named parameter. -/
inductive TupleVariableSource {L : Signature.{u, v, w}} {arity : ℕ}
    (domain : Context L arity) (Parameters : L.SortType → Type z) :
    L.SortType → Type (max u z) where
  | variable {sort} : Context.Variable domain sort →
      TupleVariableSource domain Parameters sort
  | parameter {sort} : Parameters sort →
      TupleVariableSource domain Parameters sort

namespace TupleVariableSource

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity} {sort : L.SortType}

def value (source : TupleVariableSource domain Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (tuple : M.Assignment domain) : M.Carrier sort :=
  match source with
  | .variable var => Context.Variable.lookup tuple var
  | .parameter name => parameter sort name

/-- Reindex the named parameters of a typed source. -/
def reindexParameters {OtherParameters : L.SortType → Type y}
    (source : TupleVariableSource domain Parameters sort)
    (map : ∀ nameSort, Parameters nameSort → OtherParameters nameSort) :
    TupleVariableSource domain OtherParameters sort :=
  match source with
  | .variable var => .variable var
  | .parameter name => .parameter (map sort name)

@[simp]
theorem value_reindexParameters {OtherParameters : L.SortType → Type y}
    (source : TupleVariableSource domain Parameters sort)
    (map : ∀ nameSort, Parameters nameSort → OtherParameters nameSort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ nameSort, OtherParameters nameSort → M.Carrier nameSort)
    (tuple : M.Assignment domain) :
    (source.reindexParameters map).value M parameter tuple =
      source.value M (fun nameSort name ↦ parameter nameSort (map nameSort name))
        tuple := by
  cases source <;> rfl

theorem map_value (source : TupleVariableSource domain Parameters sort)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ nameSort, Parameters nameSort → M.Carrier nameSort)
    (tuple : M.Assignment domain) :
    embedding sort (source.value M parameter tuple) =
      source.value N
        (fun nameSort name ↦ embedding nameSort (parameter nameSort name))
        (fun i ↦ embedding (domain i) (tuple i)) := by
  cases source with
  | «variable» var => cases var; rfl
  | parameter name => rfl

end TupleVariableSource

/-- One finite-parameter condition in a fixed tuple of object variables.
Every variable of the underlying formula is explicitly sourced from an
object coordinate or a named parameter. -/
structure ParameterizedFormulaCondition (L : Signature.{u, v, w})
    (Parameters : L.SortType → Type z) {arity : ℕ}
    (domain : Context L arity) where
  formulaArity : ℕ
  formulaDomain : Context L formulaArity
  source : ∀ i, TupleVariableSource domain Parameters (formulaDomain i)
  condition : FormulaCondition L formulaDomain

/-- A base-language formula whose variables are sourced from an object tuple
or a named parameter family. -/
structure ParameterizedFormula (L : Signature.{u, v, w})
    (Parameters : L.SortType → Type z) {arity : ℕ}
    (domain : Context L arity) where
  formulaArity : ℕ
  formulaDomain : Context L formulaArity
  source : ∀ i, TupleVariableSource domain Parameters (formulaDomain i)
  formula : Formula L formulaDomain

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

def condition (formula : ParameterizedFormula L Parameters domain)
    (condition : FormulaCondition L formula.formulaDomain) :
    ParameterizedFormulaCondition L Parameters domain where
  formulaArity := formula.formulaArity
  formulaDomain := formula.formulaDomain
  source := formula.source
  condition := condition

/-- The exact-truth condition associated to a parameterized formula. -/
def exact (formula : ParameterizedFormula L Parameters domain) :
    ParameterizedFormulaCondition L Parameters domain :=
  formula.condition (FormulaCondition.exact formula.formula)

/-- The `1 / (n + 1)` upper approximation to exact truth. -/
def upperReciprocal (formula : ParameterizedFormula L Parameters domain)
    (n : ℕ) : ParameterizedFormulaCondition L Parameters domain :=
  formula.condition (FormulaCondition.upperReciprocal formula.formula n)

end ParameterizedFormula

namespace ParameterizedFormulaCondition

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- Reindex every named parameter occurring in a condition. -/
def reindexParameters {OtherParameters : L.SortType → Type y}
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort) :
    ParameterizedFormulaCondition L OtherParameters domain where
  formulaArity := condition.formulaArity
  formulaDomain := condition.formulaDomain
  source := fun i ↦ (condition.source i).reindexParameters map
  condition := condition.condition

/-- Build the formula assignment selected by the object tuple and parameters. -/
def assignment (condition : ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    M.Assignment condition.formulaDomain :=
  fun i ↦ (condition.source i).value M parameter tuple

@[simp]
theorem assignment_reindexParameters
    {OtherParameters : L.SortType → Type y}
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, OtherParameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (condition.reindexParameters map).assignment M parameter tuple =
      condition.assignment M
        (fun sort name ↦ parameter sort (map sort name)) tuple := by
  funext i
  exact TupleVariableSource.value_reindexParameters
    (condition.source i) map M parameter tuple

theorem map_assignment
    (condition : ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    embedding.toEmbedding.mapAssignment
        (condition.assignment M parameter tuple) =
      condition.assignment N
        (fun sort name ↦ embedding sort (parameter sort name))
        (fun i ↦ embedding (domain i) (tuple i)) := by
  funext i
  exact (condition.source i).map_value embedding parameter tuple

/-- Satisfaction of one parameterized condition by an object tuple. -/
def SatisfiedBy (condition : ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) : Prop :=
  condition.condition.SatisfiedBy M
    (condition.assignment M parameter tuple)

@[simp]
theorem satisfiedBy_reindexParameters
    {OtherParameters : L.SortType → Type y}
    (condition : ParameterizedFormulaCondition L Parameters domain)
    (map : ∀ sort, Parameters sort → OtherParameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, OtherParameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    (condition.reindexParameters map).SatisfiedBy M parameter tuple ↔
      condition.SatisfiedBy M
        (fun sort name ↦ parameter sort (map sort name)) tuple := by
  unfold SatisfiedBy
  rw [assignment_reindexParameters]
  rfl

/-- Satisfaction is preserved and reflected by an elementary embedding when
both the object tuple and every named parameter are mapped along it. -/
theorem satisfiedBy_iff_elementaryEmbedding
    (condition : ParameterizedFormulaCondition L Parameters domain)
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M N)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) :
    condition.SatisfiedBy M parameter tuple ↔
      condition.SatisfiedBy N
        (fun sort name ↦ embedding sort (parameter sort name))
        (fun i ↦ embedding (domain i) (tuple i)) := by
  cases hcondition : condition.condition with
  | upper formula threshold =>
      simp only [SatisfiedBy, FormulaCondition.SatisfiedBy, hcondition]
      rw [embedding.map_formula formula, condition.map_assignment embedding parameter tuple]
  | lower formula threshold =>
      simp only [SatisfiedBy, FormulaCondition.SatisfiedBy, hcondition]
      rw [embedding.map_formula formula, condition.map_assignment embedding parameter tuple]

end ParameterizedFormulaCondition

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- If one tuple satisfies every reciprocal approximation to a parameterized
formula, it satisfies the exact condition. -/
theorem exact_satisfiedBy_of_forall_upperReciprocal
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain)
    (happrox : ∀ n, (formula.upperReciprocal n).SatisfiedBy M parameter tuple) :
    formula.exact.SatisfiedBy M parameter tuple := by
  apply FormulaCondition.exact_satisfiedBy_of_forall_upperReciprocal
  exact happrox

/-- Parameter sourcing does not affect monotonicity of reciprocal upper
conditions. -/
theorem upperReciprocal_satisfiedBy_of_le
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) {smaller larger : ℕ}
    (hindex : smaller ≤ larger)
    (hsatisfied : (formula.upperReciprocal larger).SatisfiedBy M parameter tuple) :
    (formula.upperReciprocal smaller).SatisfiedBy M parameter tuple :=
  FormulaCondition.upperReciprocal_satisfiedBy_of_le formula.formula M
    ((formula.upperReciprocal larger).assignment M parameter tuple) hindex hsatisfied

end ParameterizedFormula

/-- A partial type in a fixed finite tuple over arbitrary sortwise parameter
names.  Each condition mentions only a finite tuple of those parameters. -/
abbrev TuplePartialType (L : Signature.{u, v, w})
    (Parameters : L.SortType → Type z) {arity : ℕ}
    (domain : Context L arity) :=
  Set (ParameterizedFormulaCondition L Parameters domain)

namespace TuplePartialType

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- A tuple realizes a partial type after interpreting its parameter names. -/
def RealizedBy (partialType : TuplePartialType L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (tuple : M.Assignment domain) : Prop :=
  ∀ condition ∈ partialType,
    condition.SatisfiedBy M parameter tuple

theorem RealizedBy.map
    {partialType : TuplePartialType L Parameters domain}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    {tuple : M.Assignment domain}
    (hrealized : partialType.RealizedBy M parameter tuple)
    (embedding : ElementaryEmbedding M N) :
    partialType.RealizedBy N
      (fun sort name ↦ embedding sort (parameter sort name))
      (fun i ↦ embedding (domain i) (tuple i)) := by
  intro condition hcondition
  exact (condition.satisfiedBy_iff_elementaryEmbedding
    embedding parameter tuple).mp (hrealized condition hcondition)

/-- Every finite fragment of a partial type is realized in one structure. -/
def FinitelySatisfiableIn
    (partialType : TuplePartialType L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) : Prop :=
  ∀ fragment : Finset (ParameterizedFormulaCondition L Parameters domain),
    (∀ condition ∈ fragment, condition ∈ partialType) →
      ∃ tuple : M.Assignment domain,
        ∀ condition ∈ fragment,
          condition.SatisfiedBy M parameter tuple

theorem FinitelySatisfiableIn.map
    {partialType : TuplePartialType L Parameters domain}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {parameter : ∀ sort, Parameters sort → M.Carrier sort}
    (hfinite : partialType.FinitelySatisfiableIn M parameter)
    (embedding : ElementaryEmbedding M N) :
    partialType.FinitelySatisfiableIn N
      (fun sort name ↦ embedding sort (parameter sort name)) := by
  intro fragment hfragment
  obtain ⟨tuple, htuple⟩ := hfinite fragment hfragment
  refine ⟨fun i ↦ embedding (domain i) (tuple i), ?_⟩
  intro condition hcondition
  exact (condition.satisfiedBy_iff_elementaryEmbedding
    embedding parameter tuple).mp (htuple condition hcondition)

/-- A sequence is finitely satisfiable when every finite set of indices has
a common realizing tuple. -/
def SequenceFinitelySatisfiableIn
    (conditions : ℕ → ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) : Prop :=
  ∀ indices : Finset ℕ, ∃ tuple : M.Assignment domain,
    ∀ index ∈ indices,
      (conditions index).SatisfiedBy M parameter tuple

theorem range_finitelySatisfiableIn
    (conditions : ℕ → ParameterizedFormulaCondition L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    (hfinite : SequenceFinitelySatisfiableIn conditions M parameter) :
    FinitelySatisfiableIn (Set.range conditions) M parameter := by
  intro fragment hfragment
  let chooseIndex :
      (condition : ParameterizedFormulaCondition L Parameters domain) →
        condition ∈ fragment → ℕ :=
    fun condition hcondition ↦ Classical.choose (hfragment condition hcondition)
  let indices : Finset ℕ := fragment.attach.image
    (fun condition ↦ chooseIndex condition.1 condition.2)
  obtain ⟨tuple, htuple⟩ := hfinite indices
  refine ⟨tuple, ?_⟩
  intro condition hcondition
  let index := chooseIndex condition hcondition
  have hindex : index ∈ indices := by
    apply Finset.mem_image.mpr
    exact ⟨⟨condition, hcondition⟩, Finset.mem_attach _ _, rfl⟩
  have hcode : conditions index = condition :=
    Classical.choose_spec (hfragment condition hcondition)
  simpa only [hcode] using htuple index hindex

end TuplePartialType

/-- BBHU-style `kappa`-saturation, with explicit sortwise parameter names and
their total cardinal bound. -/
def IsSaturated {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (kappa : Cardinal.{max u v w x}) : Prop :=
  ∀ (Parameters : L.SortType → Type (max u v w x))
    (parameter : ∀ sort, Parameters sort → M.Carrier sort),
    #(Σ sort, Parameters sort) < kappa →
      ∀ (arity : ℕ) (domain : Context L arity)
        (partialType : TuplePartialType L Parameters domain),
        partialType.FinitelySatisfiableIn M parameter →
          ∃ tuple : M.Assignment domain,
            partialType.RealizedBy M parameter tuple

namespace IsSaturated

/-- Saturation at a larger cardinal implies saturation at every smaller
cardinal. -/
theorem mono {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {kappa lambda : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M lambda) (hkl : kappa ≤ lambda) :
    IsSaturated M kappa := by
  intro Parameters parameter hcard arity domain partialType hfinite
  exact hsaturated Parameters parameter (hcard.trans_le hkl)
    arity domain partialType hfinite

end IsSaturated

namespace ElementaryEmbedding

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, x} L}
  {N : Prestructure.{u, v, w, y} L}

/-- Source elements, universe-lifted to a chosen future target universe, for
use as parameter names before that target has been constructed. -/
def LiftedSourceNames (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) :=
  ULift.{max u v w x y} (M.Carrier sort)

/-- Interpret a lifted source name in its source structure. -/
def liftedSourceParameter
    (sort : L.SortType) :
    LiftedSourceNames.{u, v, w, x, y} M sort → M.Carrier sort :=
  fun name ↦ name.down

/-- BBHU enlargement: every finite-tuple partial type over the entire source
that is finitely satisfiable there is realized in the target. -/
def IsEnlargement (embedding : ElementaryEmbedding M N) : Prop :=
  ∀ (arity : ℕ) (domain : Context L arity)
    (partialType : TuplePartialType L
      (LiftedSourceNames.{u, v, w, x, y} M) domain),
    partialType.FinitelySatisfiableIn M
        (liftedSourceParameter (M := M)) →
      ∃ tuple : N.Assignment domain,
        partialType.RealizedBy N
          (fun sort name ↦ embedding sort name.down) tuple

/-- A sufficiently saturated target is an enlargement of a smaller source. -/
theorem isEnlargement_of_isSaturated
    {M N : Prestructure.{u, v, w, x} L}
    (embedding : ElementaryEmbedding M N)
    (kappa : Cardinal.{max u v w x})
    (hsaturated : IsSaturated N kappa)
    (hsource : #(Σ sort, LiftedSourceNames.{u, v, w, x, x} M sort) < kappa) :
    embedding.IsEnlargement := by
  intro arity domain partialType hfinite
  apply hsaturated (LiftedSourceNames.{u, v, w, x, x} M)
    (fun sort name ↦ embedding sort name.down) hsource arity domain partialType
  exact hfinite.map embedding

/-- Postcomposing an enlargement with an elementary embedding in the same
carrier universe preserves the enlargement property.  This is the form used
when a transfinite successor object is identified with the explicit
enlargement target by an isomorphism. -/
theorem IsEnlargement.comp
    {M N P : Prestructure.{u, v, w, x} L}
    {f : ElementaryEmbedding M N} (hf : f.IsEnlargement)
    (g : ElementaryEmbedding N P) : (g.comp f).IsEnlargement := by
  intro arity domain partialType hfinite
  obtain ⟨tuple, htuple⟩ := hf arity domain partialType hfinite
  refine ⟨g.toEmbedding.mapAssignment tuple, ?_⟩
  simpa [ElementaryEmbedding.comp, Embedding.comp,
    Embedding.mapAssignment] using htuple.map g

end ElementaryEmbedding

/-- An enlargement packaged with its source elementary embedding. -/
structure Enlargement {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) where
  target : Structure.{u, v, w, y} L
  embedding : ElementaryEmbedding M.toPrestructure target.toPrestructure
  isEnlargement : embedding.IsEnlargement

/-- Saturation over countable parameter families. -/
abbrev IsAlephOneSaturated {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Prop :=
  IsSaturated M ℵ₁

namespace IsAlephOneSaturated

theorem realizes_countableParameters
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M)
    {Parameters : L.SortType → Type (max u v w x)}
    [Countable (Σ sort, Parameters sort)]
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (partialType : TuplePartialType L Parameters domain)
    (hfinite : partialType.FinitelySatisfiableIn M parameter) :
    ∃ tuple : M.Assignment domain,
      partialType.RealizedBy M parameter tuple := by
  exact hsaturated Parameters parameter
    (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one)
    arity domain partialType hfinite

theorem realizes_sequence
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    (hsaturated : IsAlephOneSaturated M)
    {Parameters : L.SortType → Type (max u v w x)}
    [Countable (Σ sort, Parameters sort)]
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (conditions : ℕ → ParameterizedFormulaCondition L Parameters domain)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      conditions M parameter) :
    ∃ tuple : M.Assignment domain, ∀ index,
      (conditions index).SatisfiedBy M parameter tuple := by
  obtain ⟨tuple, htuple⟩ := hsaturated.realizes_countableParameters parameter
    (Set.range conditions) (TuplePartialType.range_finitelySatisfiableIn
      conditions M parameter hfinite)
  exact ⟨tuple, fun index ↦ htuple (conditions index) ⟨index, rfl⟩⟩

end IsAlephOneSaturated

/-- An explicit saturated elementary extension package.  Saturation is data
on a named target structure, never a global typeclass. -/
structure SaturatedExtension {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) (kappa : Cardinal.{max u v w z}) where
  target : Structure.{u, v, w, z} L
  embedding : ElementaryEmbedding M.toPrestructure target.toPrestructure
  isSaturated : IsSaturated target.toPrestructure kappa

/-- An elementary extension saturated over countable parameter families. -/
abbrev AlephOneSaturatedExtension {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) :=
  SaturatedExtension M ℵ₁

namespace AlephOneSaturatedExtension

/-- The exact paper-facing saturation move: a countable sequence of
conditions finitely satisfiable in the source is jointly realized in the
elementary extension, with all parameters transported by its embedding. -/
theorem realizes_source_sequence
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (extension : AlephOneSaturatedExtension.{u, v, w, x, z} M)
    {Parameters : L.SortType → Type (max u v w z)}
    [Countable (Σ sort, Parameters sort)]
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (conditions : ℕ → ParameterizedFormulaCondition L Parameters domain)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      conditions M.toPrestructure parameter) :
    ∃ tuple : extension.target.toPrestructure.Assignment domain, ∀ index,
      (conditions index).SatisfiedBy extension.target.toPrestructure
        (fun sort name ↦ extension.embedding sort (parameter sort name)) tuple := by
  apply IsAlephOneSaturated.realizes_sequence extension.isSaturated
    (fun sort name ↦ extension.embedding sort (parameter sort name)) conditions
  intro indices
  obtain ⟨tuple, htuple⟩ := hfinite indices
  refine ⟨fun i ↦ extension.embedding (domain i) (tuple i), ?_⟩
  intro index hindex
  exact ((conditions index).satisfiedBy_iff_elementaryEmbedding
    extension.embedding parameter tuple).mp (htuple index hindex)

/-- Approximate finite realizability in the source yields one exact zero in
the saturated elementary extension.  This is the reusable logical core of
the component-decomposition step in `axioms`. -/
theorem realizes_source_exact_of_reciprocal
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    (extension : AlephOneSaturatedExtension.{u, v, w, x, z} M)
    {Parameters : L.SortType → Type (max u v w z)}
    [Countable (Σ sort, Parameters sort)]
    (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L Parameters domain)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (fun n ↦ formula.upperReciprocal n) M.toPrestructure parameter) :
    ∃ tuple : extension.target.toPrestructure.Assignment domain,
      formula.exact.SatisfiedBy extension.target.toPrestructure
        (fun sort name ↦ extension.embedding sort (parameter sort name)) tuple := by
  obtain ⟨tuple, htuple⟩ := extension.realizes_source_sequence parameter
    (fun n ↦ formula.upperReciprocal n) hfinite
  exact ⟨tuple, formula.exact_satisfiedBy_of_forall_upperReciprocal
    extension.target.toPrestructure
    (fun sort name ↦ extension.embedding sort (parameter sort name)) tuple htuple⟩

end AlephOneSaturatedExtension

end

end ContinuousLogic
