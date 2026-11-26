import ContinuousLogic.Connective
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Limits along ultrafilters

This syntax-independent module packages the canonical limit of a family in a
compact Hausdorff space and specializes it to continuous-logic truth values.
It is the first layer of the metric ultraproduct construction.

The proof pattern is generalized from the assumption-free arbitrary-index
`UltralimitAlong` development in `norm_formula`; this module imports no sibling
namespace.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped NNReal Topology

universe u v w

namespace Ultralimit

/-- The canonical limit of a family in a compact space along an ultrafilter. -/
def along {ι : Type u} {X : Type v} [TopologicalSpace X] [CompactSpace X]
    (U : Ultrafilter ι) (values : ι → X) : X :=
  (U.map values).lim

/-- Every family converges to its canonical ultralimit. -/
theorem tendsto_along {ι : Type u} {X : Type v}
    [TopologicalSpace X] [CompactSpace X]
    (U : Ultrafilter ι) (values : ι → X) :
    Tendsto values U (𝓝 (along U values)) := by
  rw [Tendsto, ← Ultrafilter.coe_map]
  exact (U.map values).le_nhds_lim

/-- In a Hausdorff compact space, the canonical ultralimit is the unique
limit along the ultrafilter. -/
theorem eq_of_tendsto {ι : Type u} {X : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {U : Ultrafilter ι} {values : ι → X} {limit : X}
    (hlimit : Tendsto values U (𝓝 limit)) :
    along U values = limit :=
  tendsto_nhds_unique (tendsto_along U values) hlimit

/-- Eventual equality preserves a compact-Hausdorff ultralimit. -/
theorem congr {ι : Type u} {X : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {U : Ultrafilter ι} {values values' : ι → X}
    (h : values =ᶠ[U] values') :
    along U values = along U values' :=
  tendsto_nhds_unique_of_eventuallyEq
    (tendsto_along U values) (tendsto_along U values') h

/-- The ultralimit of a constant family is constant. -/
@[simp]
theorem const {ι : Type u} {X : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (U : Ultrafilter ι) (x : X) :
    along U (fun _ : ι ↦ x) = x :=
  eq_of_tendsto tendsto_const_nhds

/-- Ultralimits commute with continuous maps between compact Hausdorff
spaces. -/
theorem map_continuous {ι : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : Ultrafilter ι) (f : X → Y) (hf : Continuous f)
    (values : ι → X) :
    along U (fun i ↦ f (values i)) = f (along U values) := by
  apply eq_of_tendsto
  exact hf.continuousAt.tendsto.comp (tendsto_along U values)

/-- Reindexing a family and pushing the ultrafilter forward give the same
ultralimit. -/
theorem reindex {ι : Type u} {κ : Type v} {X : Type w}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (V : Ultrafilter κ) (g : κ → ι) (values : ι → X) :
    along (V.map g) values = along V (values ∘ g) := by
  apply eq_of_tendsto
  exact (tendsto_along (V.map g) values).comp tendsto_map

/-- Coordinatewise ultralimits give the ultralimit of a finite dependent
tuple in compact Hausdorff spaces. -/
theorem tendsto_pi {ι : Type u} {n : ℕ} {X : Fin n → Type v}
    [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)]
    (U : Ultrafilter ι) (values : (j : Fin n) → ι → X j) :
    Tendsto (fun i j ↦ values j i) U
      (𝓝 (fun j ↦ along U (values j))) := by
  rw [tendsto_pi_nhds]
  intro j
  exact tendsto_along U (values j)

end Ultralimit

namespace TruthValue

/-- The canonical truth-value ultralimit along an arbitrary ultrafilter. -/
abbrev ultralimit {ι : Type u} (U : Ultrafilter ι)
    (values : ι → ContinuousLogic.TruthValue) : ContinuousLogic.TruthValue :=
  Ultralimit.along U values

/-- An eventual real upper bound passes to a truth-value ultralimit. -/
theorem ultralimit_coe_le_of_eventually_le {ι : Type u}
    (U : Ultrafilter ι) (values : ι → TruthValue) (c : ℝ)
    (h : ∀ᶠ i in U, (values i : ℝ) ≤ c) :
    (ultralimit U values : ℝ) ≤ c := by
  apply isClosed_Iic.mem_of_tendsto
      (continuous_subtype_val.continuousAt.tendsto.comp
        (Ultralimit.tendsto_along U values))
  exact h

/-- An eventual real lower bound passes to a truth-value ultralimit. -/
theorem le_ultralimit_coe_of_eventually_le {ι : Type u}
    (U : Ultrafilter ι) (values : ι → TruthValue) (c : ℝ)
    (h : ∀ᶠ i in U, c ≤ (values i : ℝ)) :
    c ≤ (ultralimit U values : ℝ) := by
  apply isClosed_Ici.mem_of_tendsto
      (continuous_subtype_val.continuousAt.tendsto.comp
        (Ultralimit.tendsto_along U values))
  exact h

/-- Eventual pointwise order is preserved by truth-value ultralimits. -/
theorem ultralimit_mono {ι : Type u} {U : Ultrafilter ι}
    {a b : ι → TruthValue} (h : ∀ᶠ i in U, a i ≤ b i) :
    ultralimit U a ≤ ultralimit U b := by
  have ha : Tendsto (fun i ↦ (a i : ℝ)) U
      (𝓝 (ultralimit U a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U a)
  have hb : Tendsto (fun i ↦ (b i : ℝ)) U
      (𝓝 (ultralimit U b : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U b)
  exact (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    (ha.prodMk_nhds hb) h

/-- An eventual inequality with a fixed real additive error passes to
truth-value ultralimits. -/
theorem ultralimit_coe_le_of_eventually_le_add_const
    {ι : Type u} (U : Ultrafilter ι) (a b : ι → TruthValue) (ε : ℝ)
    (h : ∀ᶠ i in U, (a i : ℝ) ≤ (b i : ℝ) + ε) :
    (ultralimit U a : ℝ) ≤ (ultralimit U b : ℝ) + ε := by
  have ha : Tendsto (fun i ↦ (a i : ℝ)) U
      (𝓝 (ultralimit U a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U a)
  have hb : Tendsto (fun i ↦ (b i : ℝ)) U
      (𝓝 (ultralimit U b : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U b)
  exact (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    (ha.prodMk_nhds (hb.add tendsto_const_nhds)) h

/-- A vanishing real error can be removed after taking a truth-value
ultralimit. -/
theorem ultralimit_coe_le_of_eventually_le_add_tendsto_zero
    {ι : Type u} (U : Ultrafilter ι) (a b : ι → TruthValue)
    (error : ι → ℝ) (herror : Tendsto error U (𝓝 0))
    (h : ∀ᶠ i in U, (a i : ℝ) ≤ (b i : ℝ) + error i) :
    ultralimit U a ≤ ultralimit U b := by
  have ha : Tendsto (fun i ↦ (a i : ℝ)) U
      (𝓝 (ultralimit U a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U a)
  have hb : Tendsto (fun i ↦ (b i : ℝ)) U
      (𝓝 (ultralimit U b : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U b)
  have hle : (ultralimit U a : ℝ) ≤
      (ultralimit U b : ℝ) + 0 :=
    (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
      (ha.prodMk_nhds (hb.add herror)) h
  simpa using hle

/-- The triangle-inequality form of passage to truth-value ultralimits. -/
theorem ultralimit_coe_le_add_of_eventually_le
    {ι : Type u} (U : Ultrafilter ι) (a b c : ι → TruthValue)
    (h : ∀ᶠ i in U, (a i : ℝ) ≤ (b i : ℝ) + (c i : ℝ)) :
    (ultralimit U a : ℝ) ≤
      (ultralimit U b : ℝ) + (ultralimit U c : ℝ) := by
  have ha : Tendsto (fun i ↦ (a i : ℝ)) U
      (𝓝 (ultralimit U a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U a)
  have hb : Tendsto (fun i ↦ (b i : ℝ)) U
      (𝓝 (ultralimit U b : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U b)
  have hc : Tendsto (fun i ↦ (c i : ℝ)) U
      (𝓝 (ultralimit U c : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (Ultralimit.tendsto_along U c)
  exact (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    (ha.prodMk_nhds (hb.add hc)) h

/-- Ultralimits commute with a pointwise supremum over an arbitrary nonempty
dependent family.  No countable-incompleteness assumption on the ultrafilter
is needed: a fixed positive approximation error is removed only after taking
the limit. -/
theorem ultralimit_iSup_families {ι : Type u} {α : ι → Type v}
    [∀ i, Nonempty (α i)] (U : Ultrafilter ι)
    (values : (i : ι) → α i → TruthValue) :
    (⨆ choices : (i : ι) → α i,
        ultralimit U (fun i ↦ values i (choices i))) =
      ultralimit U (fun i ↦ ⨆ x, values i x) := by
  classical
  apply le_antisymm
  · refine iSup_le fun choices ↦ ultralimit_mono ?_
    exact Filter.Eventually.of_forall fun i ↦ le_iSup (values i) (choices i)
  · rw [← Subtype.coe_le_coe]
    change (ultralimit U (fun i ↦ ⨆ x, values i x) : ℝ) ≤
      (↑(⨆ choices : (i : ι) → α i,
        ultralimit U (fun i ↦ values i (choices i))) : ℝ)
    apply le_of_forall_pos_le_add
    intro ε hε
    choose choices hchoices using fun i ↦ exists_iSup_lt_add (values i) ε hε
    have hlimit := ultralimit_coe_le_of_eventually_le_add_const U
      (fun i ↦ ⨆ x, values i x) (fun i ↦ values i (choices i)) ε
      (Filter.Eventually.of_forall fun i ↦ (hchoices i).le)
    calc
      (ultralimit U (fun i ↦ ⨆ x, values i x) : ℝ) ≤
          (ultralimit U (fun i ↦ values i (choices i)) : ℝ) + ε := hlimit
      _ ≤ (↑(⨆ choice : (i : ι) → α i,
            ultralimit U (fun i ↦ values i (choice i))) : ℝ) + ε :=
        add_le_add_left (Subtype.coe_le_coe.mpr <| le_iSup
          (fun choice : (i : ι) → α i ↦
            ultralimit U (fun i ↦ values i (choice i))) choices) ε

/-- Ultralimits commute with a pointwise infimum over an arbitrary nonempty
dependent family. -/
theorem ultralimit_iInf_families {ι : Type u} {α : ι → Type v}
    [∀ i, Nonempty (α i)] (U : Ultrafilter ι)
    (values : (i : ι) → α i → TruthValue) :
    (⨅ choices : (i : ι) → α i,
        ultralimit U (fun i ↦ values i (choices i))) =
      ultralimit U (fun i ↦ ⨅ x, values i x) := by
  classical
  apply le_antisymm
  · rw [← Subtype.coe_le_coe]
    change (↑(⨅ choices : (i : ι) → α i,
        ultralimit U (fun i ↦ values i (choices i))) : ℝ) ≤
      (ultralimit U (fun i ↦ ⨅ x, values i x) : ℝ)
    apply le_of_forall_pos_le_add
    intro ε hε
    choose choices hchoices using fun i ↦ exists_lt_iInf_add (values i) ε hε
    have hlimit := ultralimit_coe_le_of_eventually_le_add_const U
      (fun i ↦ values i (choices i)) (fun i ↦ ⨅ x, values i x) ε
      (Filter.Eventually.of_forall fun i ↦ (hchoices i).le)
    calc
      (↑(⨅ choice : (i : ι) → α i,
          ultralimit U (fun i ↦ values i (choice i))) : ℝ) ≤
          (ultralimit U (fun i ↦ values i (choices i)) : ℝ) :=
        Subtype.coe_le_coe.mpr <| iInf_le
          (fun choice : (i : ι) → α i ↦
            ultralimit U (fun i ↦ values i (choice i))) choices
      _ ≤ (ultralimit U (fun i ↦ ⨅ x, values i x) : ℝ) + ε := hlimit
  · apply le_iInf
    intro choices
    apply ultralimit_mono
    exact Filter.Eventually.of_forall fun i ↦ iInf_le (values i) (choices i)

end TruthValue

namespace BoundedNNRealUltralimit

/-- The ultralimit of a uniformly bounded family of nonnegative reals.  The
family is first regarded as taking values in the compact interval `[0, bound]`.
-/
def lim {ι : Type u} (U : Ultrafilter ι) (bound : ℝ≥0)
    (values : ι → ℝ≥0) (hbound : ∀ i, values i ≤ bound) : ℝ≥0 :=
  (Ultralimit.along U fun i ↦
    (⟨values i, ⟨zero_le _, hbound i⟩⟩ : Set.Icc (0 : ℝ≥0) bound)).1

/-- A bounded nonnegative-real family converges to its canonical
ultralimit. -/
theorem tendsto_lim {ι : Type u} (U : Ultrafilter ι) (bound : ℝ≥0)
    (values : ι → ℝ≥0) (hbound : ∀ i, values i ≤ bound) :
    Tendsto values U (𝓝 (lim U bound values hbound)) :=
  continuous_subtype_val.continuousAt.tendsto.comp
    (Ultralimit.tendsto_along U fun i ↦
      (⟨values i, ⟨zero_le _, hbound i⟩⟩ : Set.Icc (0 : ℝ≥0) bound))

/-- The bounded ultralimit remains below its supplied bound. -/
theorem lim_le {ι : Type u} (U : Ultrafilter ι) (bound : ℝ≥0)
    (values : ι → ℝ≥0) (hbound : ∀ i, values i ≤ bound) :
    lim U bound values hbound ≤ bound :=
  (Ultralimit.along U fun i ↦
    (⟨values i, ⟨zero_le _, hbound i⟩⟩ : Set.Icc (0 : ℝ≥0) bound)).2.2

/-- A prescribed limit along the ultrafilter agrees with the canonical
bounded ultralimit. -/
theorem eq_of_tendsto {ι : Type u} {U : Ultrafilter ι} {bound : ℝ≥0}
    {values : ι → ℝ≥0} {hbound : ∀ i, values i ≤ bound} {limit : ℝ≥0}
    (hlimit : Tendsto values U (𝓝 limit)) :
    lim U bound values hbound = limit :=
  tendsto_nhds_unique (tendsto_lim U bound values hbound) hlimit

/-- Eventual equality preserves bounded nonnegative-real ultralimits. -/
theorem congr {ι : Type u} {U : Ultrafilter ι} {bound : ℝ≥0}
    {a b : ι → ℝ≥0} {ha : ∀ i, a i ≤ bound} {hb : ∀ i, b i ≤ bound}
    (h : a =ᶠ[U] b) :
    lim U bound a ha = lim U bound b hb :=
  tendsto_nhds_unique_of_eventuallyEq
    (tendsto_lim U bound a ha) (tendsto_lim U bound b hb) h

/-- The bounded ultralimit of a constant family is constant. -/
@[simp]
theorem const {ι : Type u} (U : Ultrafilter ι) (bound c : ℝ≥0)
    (hc : c ≤ bound) :
    lim U bound (fun _ : ι ↦ c) (fun _ ↦ hc) = c :=
  eq_of_tendsto tendsto_const_nhds

/-- Eventual order is preserved by bounded nonnegative-real ultralimits. -/
theorem mono {ι : Type u} {U : Ultrafilter ι} {bound : ℝ≥0}
    {a b : ι → ℝ≥0} {ha : ∀ i, a i ≤ bound} {hb : ∀ i, b i ≤ bound}
    (h : ∀ᶠ i in U, a i ≤ b i) :
    lim U bound a ha ≤ lim U bound b hb :=
  (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    ((tendsto_lim U bound a ha).prodMk_nhds (tendsto_lim U bound b hb)) h

/-- The triangle-inequality form of passage to bounded nonnegative-real
ultralimits. -/
theorem le_add {ι : Type u} {U : Ultrafilter ι} {bound : ℝ≥0}
    (a b c : ι → ℝ≥0)
    (ha : ∀ i, a i ≤ bound) (hb : ∀ i, b i ≤ bound)
    (hc : ∀ i, c i ≤ bound)
    (h : ∀ᶠ i in U, a i ≤ b i + c i) :
    lim U bound a ha ≤ lim U bound b hb + lim U bound c hc :=
  (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    ((tendsto_lim U bound a ha).prodMk_nhds
      ((tendsto_lim U bound b hb).add (tendsto_lim U bound c hc))) h

end BoundedNNRealUltralimit

/-- Truth-value ultralimits commute with every semantic connective. -/
theorem ultralimit_connective {ι : Type u} {arity : ℕ}
    (U : Ultrafilter ι) (F : Connective arity)
    (values : Fin arity → ι → TruthValue) :
    TruthValue.ultralimit U (fun i ↦ F (fun j ↦ values j i)) =
      F (fun j ↦ TruthValue.ultralimit U (values j)) := by
  apply Ultralimit.eq_of_tendsto
  exact F.uniformContinuous.continuous.continuousAt.tendsto.comp
    (Ultralimit.tendsto_pi U values)

end

end ContinuousLogic
