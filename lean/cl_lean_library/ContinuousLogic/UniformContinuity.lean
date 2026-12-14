import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Explicit uniform-continuity moduli

Continuous signatures prescribe structure-independent continuity data for
their symbols.  The canonical representation in this library is a direct
upper bound on output distance as a function of input distance.  It composes
covariantly, retains useful Lipschitz estimates, and implies Mathlib's
`UniformContinuous` proposition.

The epsilon--delta structure at the end of the file records the convention
used in BBHU and serves as an interoperability layer.  Formula recursion will
use `DistanceControl`.

The initial API was tested in `prototypes/ContinuityModulus.lean`.  Its direct
control design also follows the explicit Lipschitz bounds in the Gurarij
Banach-lattice development; the epsilon--delta proofs follow the pattern used
in `norm_formula`.
-/

namespace ContinuousLogic

open Filter
open scoped NNReal Topology

universe u v w

/-- A monotone direct upper bound on output distance.  The limit condition at
zero is what makes the bound a modulus of uniform continuity. -/
structure DistanceControl where
  toFun : ℝ≥0 → ℝ≥0
  monotone' : Monotone toFun
  map_zero' : toFun 0 = 0
  tendsto_zero' : Tendsto toFun (𝓝 0) (𝓝 0)

namespace DistanceControl

instance : CoeFun DistanceControl (fun _ ↦ ℝ≥0 → ℝ≥0) :=
  ⟨DistanceControl.toFun⟩

@[simp]
theorem map_zero (ω : DistanceControl) : ω 0 = 0 :=
  ω.map_zero'

theorem monotone (ω : DistanceControl) : Monotone ω :=
  ω.monotone'

theorem tendsto_zero (ω : DistanceControl) : Tendsto ω (𝓝 0) (𝓝 0) :=
  ω.tendsto_zero'

/-- `ω.Controls f` is the direct distance inequality associated with `ω`. -/
def Controls {α : Type u} {β : Type v} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (ω : DistanceControl) (f : α → β) : Prop :=
  ∀ x y, nndist (f x) (f y) ≤ ω (nndist x y)

/-- Pointwise comparison of distance controls.  A larger control is a weaker
but still valid bound. -/
protected def LE (ω η : DistanceControl) : Prop :=
  ∀ d, ω d ≤ η d

instance : LE DistanceControl := ⟨DistanceControl.LE⟩

theorem le_def {ω η : DistanceControl} : ω ≤ η ↔ ∀ d, ω d ≤ η d :=
  Iff.rfl

theorem le_refl (ω : DistanceControl) : ω ≤ ω :=
  fun _ ↦ le_rfl

theorem le_trans {ω η θ : DistanceControl} (hωη : ω ≤ η) (hηθ : η ≤ θ) :
    ω ≤ θ :=
  fun d ↦ (hωη d).trans (hηθ d)

/-- A valid control may be weakened pointwise. -/
theorem Controls.mono {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β]
    {ω η : DistanceControl} {f : α → β} (hf : ω.Controls f) (hωη : ω ≤ η) :
    η.Controls f := by
  intro x y
  exact (hf x y).trans (hωη _)

/-- The zero distance control, used by constant maps. -/
def zero : DistanceControl where
  toFun := fun _ ↦ 0
  monotone' := fun _ _ _ ↦ le_rfl
  map_zero' := rfl
  tendsto_zero' := tendsto_const_nhds

theorem continuous_zero : Continuous zero.toFun :=
  continuous_const

theorem zero_controls_const {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] (b : β) :
    zero.Controls (fun _ : α ↦ b) := by
  intro x y
  simp

/-- The identity distance control. -/
def id : DistanceControl where
  toFun := fun d ↦ d
  monotone' := monotone_id
  map_zero' := rfl
  tendsto_zero' := tendsto_id

theorem continuous_id : Continuous id.toFun :=
  continuous_id'

theorem id_controls {α : Type u} [PseudoMetricSpace α] :
    id.Controls (fun x : α ↦ x) := by
  intro x y
  exact le_rfl

/-- Direct controls compose covariantly by ordinary function composition. -/
def comp (outer inner : DistanceControl) : DistanceControl where
  toFun := fun d ↦ outer (inner d)
  monotone' := outer.monotone.comp inner.monotone
  map_zero' := by simp
  tendsto_zero' := outer.tendsto_zero.comp inner.tendsto_zero

@[simp]
theorem comp_apply (outer inner : DistanceControl) (d : ℝ≥0) :
    outer.comp inner d = outer (inner d) :=
  rfl

theorem Controls.comp {α : Type u} {β : Type v} {γ : Type w}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {inner outer : DistanceControl} {f : α → β} {g : β → γ}
    (hg : outer.Controls g) (hf : inner.Controls f) :
    (outer.comp inner).Controls (g ∘ f) := by
  intro x y
  exact (hg (f x) (f y)).trans
    (outer.monotone (hf x y))

/-- A direct control supplies Mathlib's ordinary uniform-continuity
proposition.  Completion and extension APIs can therefore use the standard
predicate without forgetting the stronger prescribed bound. -/
theorem Controls.uniformContinuous {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β]
    {ω : DistanceControl} {f : α → β} (hf : ω.Controls f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hzero : ContinuousAt ω.toFun 0 := by
    simpa [ContinuousAt, ω.map_zero'] using ω.tendsto_zero'
  rw [Metric.continuousAt_iff] at hzero
  obtain ⟨δ, hδ, hω⟩ := hzero ε hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hinput : dist (nndist x y) (0 : ℝ≥0) < δ := by
    change dist (nndist x y : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    simpa using hxy
  have hcontrol := hω hinput
  rw [ω.map_zero] at hcontrol
  change dist (ω (nndist x y) : ℝ) 0 < ε at hcontrol
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hcontrol
  calc
    dist (f x) (f y) = (nndist (f x) (f y) : ℝ) := by simp
    _ ≤ (ω (nndist x y) : ℝ) := by exact_mod_cast hf x y
    _ < ε := hcontrol

/-- A Lipschitz constant gives a direct distance control. -/
def lipschitz (K : ℝ≥0) : DistanceControl where
  toFun := fun d ↦ K * d
  monotone' := fun _ _ h ↦ mul_le_mul_right h K
  map_zero' := mul_zero K
  tendsto_zero' := by
    simpa [ContinuousAt] using
      (continuousAt_const.mul continuousAt_id :
        ContinuousAt (fun d : ℝ≥0 ↦ K * d) 0)

theorem continuous_lipschitz (K : ℝ≥0) : Continuous (lipschitz K).toFun :=
  continuous_const.mul continuous_id'

@[simp]
theorem lipschitz_apply (K d : ℝ≥0) : lipschitz K d = K * d :=
  rfl

theorem controls_of_lipschitzWith {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {K : ℝ≥0} {f : α → β}
    (hf : LipschitzWith K f) : (lipschitz K).Controls f := by
  intro x y
  exact hf.nndist_le x y

/-- Output distances attained by pairs whose input distance is at most `d`. -/
def oscillationSet {α : Type u} {β : Type v} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (f : α → β) (d : ℝ≥0) : Set ℝ≥0 :=
  {e | ∃ x y, nndist x y ≤ d ∧ e = nndist (f x) (f y)}

theorem oscillationSet_nonempty {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [Nonempty α]
    (f : α → β) (d : ℝ≥0) : (oscillationSet f d).Nonempty := by
  classical
  let x : α := Classical.choice inferInstance
  exact ⟨0, x, x, by simp, nndist_self (f x) |>.symm⟩

theorem oscillationSet_bddAbove {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] (f : α → β) (bound d : ℝ≥0)
    (hbound : ∀ x y, nndist (f x) (f y) ≤ bound) :
    BddAbove (oscillationSet f d) := by
  refine ⟨bound, ?_⟩
  rintro e ⟨x, y, _, rfl⟩
  exact hbound x y

/-- The canonical oscillation bound of a bounded map. -/
noncomputable def oscillation {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] (f : α → β) (d : ℝ≥0) : ℝ≥0 :=
  sSup (oscillationSet f d)

theorem oscillation_monotone {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [Nonempty α]
    (f : α → β) (bound : ℝ≥0)
    (hbound : ∀ x y, nndist (f x) (f y) ≤ bound) :
    Monotone (oscillation f) := by
  intro d e hde
  apply csSup_le_csSup (oscillationSet_bddAbove f bound e hbound)
    (oscillationSet_nonempty f d)
  rintro output ⟨x, y, hxy, rfl⟩
  exact ⟨x, y, hxy.trans hde, rfl⟩

/-- Uniformly continuous maps send zero-distance pairs to zero-distance
pairs, even when the spaces are not separated. -/
theorem nndist_image_eq_zero_of_uniformContinuous {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {f : α → β}
    (hf : UniformContinuous f) {x y : α} (hxy : nndist x y = 0) :
    nndist (f x) (f y) = 0 := by
  by_contra hne
  have hout : 0 < (nndist (f x) (f y) : ℝ) := by
    exact_mod_cast (pos_of_ne_zero hne)
  obtain ⟨δ, hδ, hmodulus⟩ :=
    Metric.uniformContinuous_iff.mp hf _ hout
  have hinput : dist x y < δ := by
    change (nndist x y : ℝ) < δ
    simp [hxy, hδ]
  have himage := hmodulus hinput
  change (nndist (f x) (f y) : ℝ) <
    (nndist (f x) (f y) : ℝ) at himage
  exact (lt_irrefl _ himage)

theorem oscillation_zero {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [Nonempty α]
    (f : α → β) (hf : UniformContinuous f) : oscillation f 0 = 0 := by
  apply le_antisymm
  · apply csSup_le (oscillationSet_nonempty f 0)
    rintro output ⟨x, y, hxy, rfl⟩
    have hzero : nndist x y = 0 := nonpos_iff_eq_zero.mp hxy
    simp [nndist_image_eq_zero_of_uniformContinuous hf hzero]
  · exact zero_le _

theorem tendsto_oscillation_zero {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [Nonempty α]
    (f : α → β) (hf : UniformContinuous f) :
    Tendsto (oscillation f) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hmodulus⟩ :=
    Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun d hd ↦ ?_⟩
  have hd' : (d : ℝ) < δ := by
    change |(d : ℝ) - 0| < δ at hd
    simpa [abs_of_nonneg (NNReal.coe_nonneg d)] using hd
  let εhalf : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hsup : oscillation f d ≤ εhalf := by
    apply csSup_le (oscillationSet_nonempty f d)
    rintro output ⟨x, y, hxy, rfl⟩
    have hinput : dist x y < δ := by
      calc
        dist x y = (nndist x y : ℝ) := rfl
        _ ≤ (d : ℝ) := by exact_mod_cast hxy
        _ < δ := hd'
    exact_mod_cast (hmodulus hinput).le
  change dist (oscillation f d : ℝ) (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (NNReal.coe_nonneg (oscillation f d))]
  exact lt_of_le_of_lt (by exact_mod_cast hsup) (half_lt_self hε)

/-- A bounded uniformly continuous map has a canonical direct distance
control, obtained as the supremum of its output oscillations on input balls. -/
noncomputable def ofUniformContinuousBounded {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [Nonempty α]
    (f : α → β) (bound : ℝ≥0)
    (hbound : ∀ x y, nndist (f x) (f y) ≤ bound)
    (hf : UniformContinuous f) : DistanceControl where
  toFun := oscillation f
  monotone' := oscillation_monotone f bound hbound
  map_zero' := oscillation_zero f hf
  tendsto_zero' := tendsto_oscillation_zero f hf

/-- The canonical oscillation control bounds the original map. -/
theorem ofUniformContinuousBounded_controls {α : Type u} {β : Type v}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [Nonempty α]
    (f : α → β) (bound : ℝ≥0)
    (hbound : ∀ x y, nndist (f x) (f y) ≤ bound)
    (hf : UniformContinuous f) :
    (ofUniformContinuousBounded f bound hbound hf).Controls f := by
  intro x y
  apply le_csSup (oscillationSet_bddAbove f bound _ hbound)
  exact ⟨x, y, le_rfl, rfl⟩

/-- The pointwise sum of finitely many distance controls.  This is a convenient
coarse control for finite dependent tuples; the empty sum is the zero
control. -/
def finSum {n : ℕ} (ω : Fin n → DistanceControl) : DistanceControl where
  toFun := fun d ↦ ∑ i, ω i d
  monotone' := by
    intro d e hde
    exact Finset.sum_le_sum fun i _ ↦ (ω i).monotone hde
  map_zero' := by simp
  tendsto_zero' := by
    simpa using
      (tendsto_finset_sum Finset.univ fun i _ ↦ (ω i).tendsto_zero)

@[simp]
theorem finSum_apply {n : ℕ} (ω : Fin n → DistanceControl) (d : ℝ≥0) :
    finSum ω d = ∑ i, ω i d :=
  rfl

theorem le_finSum {n : ℕ} (ω : Fin n → DistanceControl) (i : Fin n) :
    ω i ≤ finSum ω := by
  intro d
  exact Finset.single_le_sum (fun j _ ↦ zero_le (ω j d)) (Finset.mem_univ i)

/-- Coordinatewise controlled maps into a finite dependent product are
controlled by the pointwise sum of their moduli. -/
theorem finSum_controls {n : ℕ} {α : Type u} {β : Fin n → Type v}
    [PseudoMetricSpace α] [∀ i, PseudoMetricSpace (β i)]
    (ω : Fin n → DistanceControl) (f : ∀ i, α → β i)
    (hf : ∀ i, (ω i).Controls (f i)) :
    (finSum ω).Controls (fun x i ↦ f i x) := by
  intro x y
  rw [nndist_pi_le_iff]
  intro i
  exact (hf i x y).trans (le_finSum ω i _)

end DistanceControl

/-- An explicit epsilon--delta modulus in the orientation used by BBHU. -/
structure EpsilonDeltaModulus where
  delta : ℝ≥0 → ℝ≥0
  delta_pos : ∀ {ε : ℝ≥0}, 0 < ε → 0 < delta ε
  monotone_delta : Monotone delta

namespace EpsilonDeltaModulus

instance : CoeFun EpsilonDeltaModulus (fun _ ↦ ℝ≥0 → ℝ≥0) :=
  ⟨EpsilonDeltaModulus.delta⟩

/-- `μ.Controls f` says that `μ` is an epsilon--delta modulus for `f`. -/
def Controls {α : Type u} {β : Type v} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (μ : EpsilonDeltaModulus) (f : α → β) : Prop :=
  ∀ ⦃ε : ℝ≥0⦄, 0 < ε → ∀ ⦃x y : α⦄,
    nndist x y < μ ε → nndist (f x) (f y) < ε

def id : EpsilonDeltaModulus where
  delta := fun ε ↦ ε
  delta_pos := fun hε ↦ hε
  monotone_delta := monotone_id

theorem id_controls {α : Type u} [PseudoMetricSpace α] :
    id.Controls (fun x : α ↦ x) := by
  intro ε _ x y hxy
  exact hxy

/-- For epsilon--delta moduli, first ask the outer map for an intermediate
tolerance and then feed it to the inner map. -/
def comp (outer inner : EpsilonDeltaModulus) : EpsilonDeltaModulus where
  delta := fun ε ↦ inner (outer ε)
  delta_pos := fun hε ↦ inner.delta_pos (outer.delta_pos hε)
  monotone_delta := inner.monotone_delta.comp outer.monotone_delta

theorem Controls.comp {α : Type u} {β : Type v} {γ : Type w}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {inner outer : EpsilonDeltaModulus} {f : α → β} {g : β → γ}
    (hg : outer.Controls g) (hf : inner.Controls f) :
    (outer.comp inner).Controls (g ∘ f) := by
  intro ε hε x y hxy
  exact hg hε (hf (outer.delta_pos hε) hxy)

end EpsilonDeltaModulus

end ContinuousLogic
