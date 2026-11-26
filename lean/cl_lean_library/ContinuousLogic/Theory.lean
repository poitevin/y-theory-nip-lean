import ContinuousLogic.Condition
import ContinuousLogic.Substructure

/-!
# Theories and elementary equivalence

A theory is literally a set of closed rational conditions.  This keeps
satisfaction separate from equality of sentence values and supplies the
correct input type for compactness.  Complete theories and elementary
equivalence are semantic definitions over the same generic signature.
-/

namespace ContinuousLogic

universe u v w x y

/-- A continuous theory is a set of closed rational conditions. -/
abbrev Theory (L : Signature.{u, v, w}) := Set (ClosedCondition L)

namespace Theory

/-- A prestructure models a theory when it satisfies each of its conditions. -/
def Models {L : Signature.{u, v, w}} (theory : Theory L)
    (M : Prestructure.{u, v, w, x} L) : Prop :=
  ∀ condition ∈ theory, condition.SatisfiedBy M

/-- A theory is satisfiable in a carrier universe when it has a prestructure
model whose carriers live in that universe. -/
def SatisfiableIn {L : Signature.{u, v, w}} (theory : Theory L) : Prop :=
  ∃ M : Prestructure.{u, v, w, x} L, Models theory M

/-- The complete closed-condition theory of a prestructure. -/
def completeTheory {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Theory L :=
  {condition | condition.SatisfiedBy M}

@[simp]
theorem mem_completeTheory {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (condition : ClosedCondition L) :
    condition ∈ completeTheory M ↔ condition.SatisfiedBy M :=
  Iff.rfl

/-- Every prestructure models its complete theory. -/
theorem models_completeTheory {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Models (completeTheory M) M :=
  fun _ h ↦ h

end Theory

/-- Two prestructures are elementarily equivalent when every sentence has the
same truth value in both. -/
def ElementarilyEquivalent {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L) : Prop :=
  ∀ sentence : Formula.Sentence L,
    Formula.sentenceValue sentence M = Formula.sentenceValue sentence N

/-- Any model of all closed conditions true in `M` has exactly the same
sentence values as `M`.  Both orientations of rational closed conditions are
essential here. -/
theorem Theory.elementarilyEquivalent_of_models_completeTheory
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L)
    (hmodels : Theory.Models (Theory.completeTheory M) N) :
    ElementarilyEquivalent M N := by
  intro sentence
  apply Subtype.ext
  apply le_antisymm
  · by_contra hle
    have hlt : (Formula.sentenceValue sentence N : ℝ) <
        (Formula.sentenceValue sentence M : ℝ) := lt_of_not_ge hle
    obtain ⟨q, hnq, hqm⟩ := exists_rat_btwn hlt
    let threshold : RationalTruthValue :=
      ⟨q, by
        constructor
        · exact_mod_cast
            (lt_of_le_of_lt
              (Formula.sentenceValue sentence N).property.1 hnq).le
        · exact_mod_cast
            (lt_of_lt_of_le hqm
              (Formula.sentenceValue sentence M).property.2).le⟩
    have hm : (ClosedCondition.lower sentence threshold).SatisfiedBy M := by
      exact hqm.le
    have hn := hmodels (ClosedCondition.lower sentence threshold) hm
    exact (not_le_of_gt hnq) hn
  · by_contra hle
    have hlt : (Formula.sentenceValue sentence M : ℝ) <
        (Formula.sentenceValue sentence N : ℝ) := lt_of_not_ge hle
    obtain ⟨q, hmq, hqn⟩ := exists_rat_btwn hlt
    let threshold : RationalTruthValue :=
      ⟨q, by
        constructor
        · exact_mod_cast
            (lt_of_le_of_lt
              (Formula.sentenceValue sentence M).property.1 hmq).le
        · exact_mod_cast
            (lt_of_lt_of_le hqn
              (Formula.sentenceValue sentence N).property.2).le⟩
    have hm : (ClosedCondition.upper sentence threshold).SatisfiedBy M := by
      exact hmq.le
    have hn := hmodels (ClosedCondition.upper sentence threshold) hm
    exact (not_le_of_gt hqn) hn

/-- Equality of all closed rational conditions is equivalent to equality of
all sentence values. -/
theorem Theory.completeTheory_eq_iff_elementarilyEquivalent
    {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L) :
    Theory.completeTheory M = Theory.completeTheory N ↔
      ElementarilyEquivalent M N := by
  constructor
  · intro htheory sentence
    apply Subtype.ext
    apply le_antisymm
    · by_contra hle
      have hlt : (Formula.sentenceValue sentence N : ℝ) <
          (Formula.sentenceValue sentence M : ℝ) := lt_of_not_ge hle
      obtain ⟨q, hnq, hqm⟩ := exists_rat_btwn hlt
      let threshold : RationalTruthValue :=
        ⟨q, by
          constructor
          · exact_mod_cast
              (lt_of_le_of_lt
                (Formula.sentenceValue sentence N).property.1 hnq).le
          · exact_mod_cast
              (lt_of_lt_of_le hqm
                (Formula.sentenceValue sentence M).property.2).le⟩
      have hn : (ClosedCondition.upper sentence threshold).SatisfiedBy N := by
        exact hnq.le
      have hm : (ClosedCondition.upper sentence threshold).SatisfiedBy M := by
        change ClosedCondition.upper sentence threshold ∈
          Theory.completeTheory M
        rw [htheory]
        exact hn
      exact (not_le_of_gt hqm) hm
    · by_contra hle
      have hlt : (Formula.sentenceValue sentence M : ℝ) <
          (Formula.sentenceValue sentence N : ℝ) := lt_of_not_ge hle
      obtain ⟨q, hmq, hqn⟩ := exists_rat_btwn hlt
      let threshold : RationalTruthValue :=
        ⟨q, by
          constructor
          · exact_mod_cast
              (lt_of_le_of_lt
                (Formula.sentenceValue sentence M).property.1 hmq).le
          · exact_mod_cast
              (lt_of_lt_of_le hqn
                (Formula.sentenceValue sentence N).property.2).le⟩
      have hm : (ClosedCondition.upper sentence threshold).SatisfiedBy M := by
        exact hmq.le
      have hn : (ClosedCondition.upper sentence threshold).SatisfiedBy N := by
        change ClosedCondition.upper sentence threshold ∈
          Theory.completeTheory N
        rw [← htheory]
        exact hm
      exact (not_le_of_gt hqn) hn
  · intro hequiv
    ext condition
    cases condition with
    | upper sentence threshold =>
        change (Formula.sentenceValue sentence M : ℝ) ≤
            ((threshold : ℚ) : ℝ) ↔
          (Formula.sentenceValue sentence N : ℝ) ≤ ((threshold : ℚ) : ℝ)
        rw [hequiv sentence]
    | lower sentence threshold =>
        change ((threshold : ℚ) : ℝ) ≤
            (Formula.sentenceValue sentence M : ℝ) ↔
          ((threshold : ℚ) : ℝ) ≤ (Formula.sentenceValue sentence N : ℝ)
        rw [hequiv sentence]

namespace ElementaryEmbedding

/-- Elementary embeddings preserve all sentence values. -/
theorem sentenceValue_eq {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : ElementaryEmbedding M N)
    (sentence : Formula.Sentence L) :
    Formula.sentenceValue sentence M = Formula.sentenceValue sentence N := by
  change Formula.realize M sentence _ = Formula.realize N sentence _
  rw [f.map_formula]
  congr
  funext i
  exact Fin.elim0 i

/-- Elementary embeddings preserve and reflect every closed condition. -/
theorem satisfiedBy_iff {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : ElementaryEmbedding M N)
    (condition : ClosedCondition L) :
    condition.SatisfiedBy M ↔ condition.SatisfiedBy N := by
  cases condition with
  | upper sentence threshold =>
      simp only [ClosedCondition.SatisfiedBy]
      rw [f.sentenceValue_eq sentence]
  | lower sentence threshold =>
      simp only [ClosedCondition.SatisfiedBy]
      rw [f.sentenceValue_eq sentence]

/-- The domain and codomain of an elementary embedding are elementarily
equivalent. -/
theorem elementarilyEquivalent {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : ElementaryEmbedding M N) :
    ElementarilyEquivalent M N :=
  f.sentenceValue_eq

/-- Theory satisfaction is invariant along elementary embeddings. -/
theorem models_iff {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : ElementaryEmbedding M N)
    (theory : Theory L) : Theory.Models theory M ↔ Theory.Models theory N := by
  constructor <;> intro h condition hcondition
  · exact (f.satisfiedBy_iff condition).mp (h condition hcondition)
  · exact (f.satisfiedBy_iff condition).mpr (h condition hcondition)

end ElementaryEmbedding

namespace Substructure

/-- A substructure is elementary when its canonical inclusion preserves every
formula under every assignment. -/
def IsElementary {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L} (A : Substructure M) : Prop :=
  A.inclusion.IsElementary

/-- Package an elementary substructure's canonical inclusion as an elementary
embedding. -/
def elementaryEmbedding {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L} (A : Substructure M)
    (hA : A.IsElementary) : ElementaryEmbedding A.toPrestructure M where
  toEmbedding := A.inclusion
  map_formula := hA

end Substructure

end ContinuousLogic
