import ContinuousLogic.Constants
import ContinuousLogic.Los
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.AtTopBot.Prod

/-!
# Compactness for continuous theories

Finite fragments are indexed by `Finset T` and ordered by inclusion.  An
ultrafilter extending the resulting `atTop` filter eventually contains every
fixed condition.  Choosing a model of each finite fragment and applying Łoś
to their completed metric reduced product yields a model of the whole theory.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped Topology

universe u v w x z

namespace Theory

variable {L : Signature.{u, v, w}}

/-- A theory is finitely satisfiable in carrier universe `x` when every
finite family of its named conditions has a common prestructure model. -/
def FinitelySatisfiableIn (theory : Theory L) : Prop :=
  ∀ fragment : Finset theory,
    ∃ M : Prestructure.{u, v, w, x} L,
      ∀ condition ∈ fragment, condition.1.SatisfiedBy M

/-- The directed ultrafilter on the finite fragments of a theory. -/
def fragmentUltrafilter (theory : Theory L) :
    Ultrafilter (Finset theory) := by
  classical
  exact Ultrafilter.of atTop

/-- The fragment ultrafilter extends the inclusion-directed `atTop` filter. -/
theorem fragmentUltrafilter_le_atTop (theory : Theory L) :
    (fragmentUltrafilter theory : Filter (Finset theory)) ≤ atTop := by
  classical
  exact Ultrafilter.of_le atTop

/-- Every fixed named condition belongs to the finite fragment eventually. -/
theorem eventually_mem_fragmentUltrafilter {theory : Theory L}
    (condition : theory) :
    ∀ᶠ fragment : Finset theory in fragmentUltrafilter theory,
      condition ∈ fragment := by
  classical
  have htail : ∀ᶠ fragment : Finset theory in atTop,
      ({condition} : Finset theory) ≤ fragment :=
    eventually_ge_atTop {condition}
  filter_upwards [fragmentUltrafilter_le_atTop theory htail] with fragment hfragment
  exact hfragment (Finset.mem_singleton_self condition)

/-- A chosen model of one finite fragment. -/
def finiteFragmentModel {theory : Theory L}
    (hfinite : FinitelySatisfiableIn.{u, v, w, x} theory)
    (fragment : Finset theory) : Prestructure.{u, v, w, x} L :=
  Classical.choose (hfinite fragment)

/-- The chosen finite-fragment model satisfies every named condition in its
fragment. -/
theorem finiteFragmentModel_satisfies {theory : Theory L}
    (hfinite : FinitelySatisfiableIn.{u, v, w, x} theory)
    (fragment : Finset theory) (condition : theory)
    (hcondition : condition ∈ fragment) :
    condition.1.SatisfiedBy (finiteFragmentModel hfinite fragment) :=
  Classical.choose_spec (hfinite fragment) condition hcondition

/-- Exact compactness for arbitrary theories.  The resulting model is the
completed metric reduced product of chosen finite-fragment models. -/
theorem compactness {theory : Theory L}
    (hfinite : FinitelySatisfiableIn.{u, v, w, x} theory) :
    ∃ M : Structure.{u, v, w, max x (max u (max v w))} L,
      Models theory M.toPrestructure := by
  let U := fragmentUltrafilter theory
  let factors : Finset theory → Prestructure.{u, v, w, x} L :=
    finiteFragmentModel hfinite
  refine ⟨ReducedProduct.completedReducedProduct U factors, ?_⟩
  intro condition hcondition
  let namedCondition : theory := ⟨condition, hcondition⟩
  have heventually : ∀ᶠ fragment : Finset theory in U,
      namedCondition ∈ fragment := by
    simpa only [U] using
      (eventually_mem_fragmentUltrafilter namedCondition)
  cases condition with
  | upper sentence threshold =>
      change (Formula.sentenceValue sentence
          (ReducedProduct.completedReducedProduct U factors).toPrestructure : ℝ) ≤
        ((threshold : ℚ) : ℝ)
      rw [ReducedProduct.sentenceValue_completed]
      apply TruthValue.ultralimit_coe_le_of_eventually_le
      filter_upwards [heventually] with fragment hmem
      exact finiteFragmentModel_satisfies hfinite fragment namedCondition hmem
  | lower sentence threshold =>
      change ((threshold : ℚ) : ℝ) ≤
        (Formula.sentenceValue sentence
          (ReducedProduct.completedReducedProduct U factors).toPrestructure : ℝ)
      rw [ReducedProduct.sentenceValue_completed]
      apply TruthValue.le_ultralimit_coe_of_eventually_le
      filter_upwards [heventually] with fragment hmem
      exact finiteFragmentModel_satisfies hfinite fragment namedCondition hmem

/-- Directed indices for approximate compactness: a finite fragment and an
accuracy counter. -/
abbrev ApproximationIndex (theory : Theory L) :=
  Finset theory × ℕ

/-- The positive error `1/(n+1)` attached to an approximation index. -/
def approximationError {theory : Theory L}
    (index : ApproximationIndex theory) : ℝ :=
  1 / ((index.2 : ℝ) + 1)

theorem approximationError_pos {theory : Theory L}
    (index : ApproximationIndex theory) :
    0 < approximationError index := by
  apply one_div_pos.mpr
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg index.2) zero_lt_one

/-- The directed ultrafilter used for approximate compactness. -/
def approximationUltrafilter (theory : Theory L) :
    Ultrafilter (ApproximationIndex theory) := by
  classical
  exact Ultrafilter.of atTop

theorem approximationUltrafilter_le_atTop (theory : Theory L) :
    (approximationUltrafilter theory : Filter (ApproximationIndex theory)) ≤
      atTop := by
  classical
  exact Ultrafilter.of_le atTop

/-- Every fixed condition occurs eventually in the approximate-fragment
ultrafilter. -/
theorem eventually_mem_approximationUltrafilter {theory : Theory L}
    (condition : theory) :
    ∀ᶠ index : ApproximationIndex theory in approximationUltrafilter theory,
      condition ∈ index.1 := by
  classical
  have htail : ∀ᶠ index : ApproximationIndex theory in atTop,
      (({condition} : Finset theory), 0) ≤ index :=
    eventually_ge_atTop ({condition}, 0)
  filter_upwards [approximationUltrafilter_le_atTop theory htail] with index hindex
  exact hindex.1 (Finset.mem_singleton_self condition)

/-- The approximation errors tend to zero along the directed ultrafilter. -/
theorem tendsto_approximationError_zero (theory : Theory L) :
    Tendsto (approximationError (theory := theory))
      (approximationUltrafilter theory) (𝓝 0) := by
  classical
  have hsnd : Tendsto
      (fun index : ApproximationIndex theory ↦ index.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have herror : Tendsto (approximationError (theory := theory))
      atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
  exact herror.mono_left (approximationUltrafilter_le_atTop theory)

/-- Approximate finite satisfiability: each finite fragment is realizable at
every positive additive error. -/
def ApproximatelyFinitelySatisfiableIn (theory : Theory L) : Prop :=
  ∀ (fragment : Finset theory) (error : ℝ), 0 < error →
    ∃ M : Prestructure.{u, v, w, x} L,
      ∀ condition ∈ fragment,
        condition.1.ApproximatelySatisfiedBy M error

/-- Exact finite satisfiability implies approximate finite satisfiability. -/
theorem approximatelyFinitelySatisfiableIn_of_finitelySatisfiableIn
    {theory : Theory L}
    (hfinite : FinitelySatisfiableIn.{u, v, w, x} theory) :
    ApproximatelyFinitelySatisfiableIn.{u, v, w, x} theory := by
  intro fragment error herror
  obtain ⟨M, hM⟩ := hfinite fragment
  refine ⟨M, ?_⟩
  intro condition hcondition
  exact condition.1.approximatelySatisfiedBy_of_satisfiedBy
    M (hM condition hcondition) herror.le

/-- A chosen approximate model at one directed index. -/
def finiteApproximationModel {theory : Theory L}
    (hfinite : ApproximatelyFinitelySatisfiableIn.{u, v, w, x} theory)
    (index : ApproximationIndex theory) : Prestructure.{u, v, w, x} L :=
  Classical.choose
    (hfinite index.1 (approximationError index) (approximationError_pos index))

theorem finiteApproximationModel_satisfies {theory : Theory L}
    (hfinite : ApproximatelyFinitelySatisfiableIn.{u, v, w, x} theory)
    (index : ApproximationIndex theory) (condition : theory)
    (hcondition : condition ∈ index.1) :
    condition.1.ApproximatelySatisfiedBy
      (finiteApproximationModel hfinite index) (approximationError index) :=
  Classical.choose_spec
    (hfinite index.1 (approximationError index) (approximationError_pos index))
    condition hcondition

/-- Approximate compactness: approximate realization of every finite fragment
at every positive error yields an exact model of the whole theory. -/
theorem compactness_of_approximatelyFinitelySatisfiable
    {theory : Theory L}
    (hfinite : ApproximatelyFinitelySatisfiableIn.{u, v, w, x} theory) :
    ∃ M : Structure.{u, v, w, max x (max u (max v w))} L,
      Models theory M.toPrestructure := by
  let U := approximationUltrafilter theory
  let factors : ApproximationIndex theory → Prestructure.{u, v, w, x} L :=
    finiteApproximationModel hfinite
  refine ⟨ReducedProduct.completedReducedProduct U factors, ?_⟩
  intro condition hcondition
  let namedCondition : theory := ⟨condition, hcondition⟩
  have heventually : ∀ᶠ index : ApproximationIndex theory in U,
      namedCondition ∈ index.1 := by
    simpa only [U] using
      (eventually_mem_approximationUltrafilter namedCondition)
  have herror : Tendsto (approximationError (theory := theory)) U (𝓝 0) := by
    simpa only [U] using tendsto_approximationError_zero theory
  cases condition with
  | upper sentence threshold =>
      change (Formula.sentenceValue sentence
          (ReducedProduct.completedReducedProduct U factors).toPrestructure : ℝ) ≤
        ((threshold : ℚ) : ℝ)
      rw [ReducedProduct.sentenceValue_completed]
      have hvalues : Tendsto
          (fun index ↦ (Formula.sentenceValue sentence (factors index) : ℝ)) U
          (𝓝 (TruthValue.ultralimit U (fun index ↦
            Formula.sentenceValue sentence (factors index)) : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp
          (Ultralimit.tendsto_along U fun index ↦
            Formula.sentenceValue sentence (factors index))
      have hineq : ∀ᶠ index in U,
          (Formula.sentenceValue sentence (factors index) : ℝ) ≤
            ((threshold : ℚ) : ℝ) + approximationError index := by
        filter_upwards [heventually] with index hmem
        exact finiteApproximationModel_satisfies
          hfinite index namedCondition hmem
      have hlimit := (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
        (hvalues.prodMk_nhds (tendsto_const_nhds.add herror)) hineq
      simpa using hlimit
  | lower sentence threshold =>
      change ((threshold : ℚ) : ℝ) ≤
        (Formula.sentenceValue sentence
          (ReducedProduct.completedReducedProduct U factors).toPrestructure : ℝ)
      rw [ReducedProduct.sentenceValue_completed]
      have hvalues : Tendsto
          (fun index ↦ (Formula.sentenceValue sentence (factors index) : ℝ)) U
          (𝓝 (TruthValue.ultralimit U (fun index ↦
            Formula.sentenceValue sentence (factors index)) : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp
          (Ultralimit.tendsto_along U fun index ↦
            Formula.sentenceValue sentence (factors index))
      have hineq : ∀ᶠ index in U,
          ((threshold : ℚ) : ℝ) ≤
            (Formula.sentenceValue sentence (factors index) : ℝ) +
              approximationError index := by
        filter_upwards [heventually] with index hmem
        exact finiteApproximationModel_satisfies
          hfinite index namedCondition hmem
      have hlimit := (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
        (tendsto_const_nhds.prodMk_nhds (hvalues.add herror)) hineq
      simpa using hlimit

/-- The theory asserting exact truth of every sentence in a set. -/
def exactSentenceTheory (sentences : Set (Formula.Sentence L)) : Theory L :=
  ClosedCondition.exact '' sentences

/-- A chosen source sentence for a named condition in an exact-sentence
theory. -/
def exactSentenceOut {sentences : Set (Formula.Sentence L)}
    (condition : exactSentenceTheory sentences) : sentences :=
  ⟨Classical.choose condition.2, (Classical.choose_spec condition.2).1⟩

theorem exactSentenceOut_spec {sentences : Set (Formula.Sentence L)}
    (condition : exactSentenceTheory sentences) :
    ClosedCondition.exact (exactSentenceOut condition).1 = condition.1 :=
  (Classical.choose_spec condition.2).2

/-- Finite satisfiability specialized to exact-zero sentence conditions. -/
def ExactSentencesFinitelySatisfiableIn
    (sentences : Set (Formula.Sentence L)) : Prop :=
  ∀ fragment : Finset sentences,
    ∃ M : Prestructure.{u, v, w, x} L,
      ∀ sentence ∈ fragment,
        Formula.sentenceValue sentence.1 M = trueValue

theorem finitelySatisfiableIn_exactSentenceTheory
    {sentences : Set (Formula.Sentence L)}
    (hfinite : ExactSentencesFinitelySatisfiableIn.{u, v, w, x} sentences) :
    FinitelySatisfiableIn.{u, v, w, x} (exactSentenceTheory sentences) := by
  classical
  intro fragment
  let sentenceFragment : Finset sentences := fragment.image exactSentenceOut
  obtain ⟨M, hM⟩ := hfinite sentenceFragment
  refine ⟨M, ?_⟩
  intro condition hcondition
  rw [← exactSentenceOut_spec condition]
  apply (ClosedCondition.exact_satisfiedBy_iff
    (exactSentenceOut condition).1 M).mpr
  apply hM
  exact Finset.mem_image.mpr ⟨condition, hcondition, rfl⟩

/-- Exact-zero compactness for an arbitrary set of sentences. -/
theorem compactness_exactSentences
    {sentences : Set (Formula.Sentence L)}
    (hfinite : ExactSentencesFinitelySatisfiableIn.{u, v, w, x} sentences) :
    ∃ M : Structure.{u, v, w, max x (max u (max v w))} L,
      ∀ sentence ∈ sentences,
        Formula.sentenceValue sentence M.toPrestructure = trueValue := by
  obtain ⟨M, hM⟩ := compactness
    (finitelySatisfiableIn_exactSentenceTheory hfinite)
  refine ⟨M, ?_⟩
  intro sentence hsentence
  exact (ClosedCondition.exact_satisfiedBy_iff sentence M.toPrestructure).mp
    (hM (ClosedCondition.exact sentence) ⟨sentence, hsentence, rfl⟩)

end Theory

/-- A partial type with an arbitrary sort-indexed family of parameter names is
a theory in the corresponding constant expansion. -/
abbrev PartialType (L : Signature.{u, v, w})
    (Parameters : L.SortType → Type z) :=
  Theory (L.withConstants Parameters)

namespace PartialType

/-- Compactness for partial types over arbitrary parameter-name families. -/
theorem compactness {L : Signature.{u, v, w}}
    {Parameters : L.SortType → Type z}
    {partialType : PartialType L Parameters}
    (hfinite : Theory.FinitelySatisfiableIn.{u, max u v z, w, x}
      partialType) :
    ∃ M : Structure.{u, max u v z, w,
        max x (max u (max (max u v z) w))} (L.withConstants Parameters),
      Theory.Models partialType M.toPrestructure :=
  Theory.compactness hfinite

/-- Approximate compactness for partial types over arbitrary parameter-name
families. -/
theorem compactness_of_approximatelyFinitelySatisfiable
    {L : Signature.{u, v, w}}
    {Parameters : L.SortType → Type z}
    {partialType : PartialType L Parameters}
    (hfinite : Theory.ApproximatelyFinitelySatisfiableIn.{u, max u v z, w, x}
      partialType) :
    ∃ M : Structure.{u, max u v z, w,
        max x (max u (max (max u v z) w))} (L.withConstants Parameters),
      Theory.Models partialType M.toPrestructure :=
  Theory.compactness_of_approximatelyFinitelySatisfiable hfinite

end PartialType

end

end ContinuousLogic
