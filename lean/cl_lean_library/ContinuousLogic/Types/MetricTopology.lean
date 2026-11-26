import ContinuousLogic.Types.Metric
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness and topology of the intrinsic type metric

The complete type space already carries its compact logic topology, which is
generally coarser than the intrinsic metric topology.  We keep those
topologies separate by putting the intrinsic metric on the explicit wrapper
`IntrinsicTypeSpace`.  The forgetful map to the logic-topological complete
type space is continuous, and the intrinsic metric presentation is complete.
-/

namespace ContinuousLogic

noncomputable section

open Filter Set TopologicalSpace
open scoped NNReal Topology

universe u v w x z

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Closed intrinsic balls are closed in the compact logic topology. -/
theorem isClosed_intrinsicNNDist_le
    (center : CompleteTypeSpace M parameter domain) (radius : ℝ≥0) :
    IsClosed { type | intrinsicNNDist center type ≤ radius } := by
  let admissible : Set
      (CompleteTypeSpace M parameter (Context.double domain)) :=
    { joint |
      (pairRestriction (domain := domain) M parameter joint).1 = center ∧
        jointDistance (domain := domain) joint ≤ radius }
  have hadmissibleClosed : IsClosed admissible := by
    exact (isClosed_eq
      ((continuous_fst.comp
        (continuous_pairRestriction (domain := domain) M parameter)))
      continuous_const).inter
        (isClosed_Iic.preimage
          (continuous_jointDistance (domain := domain) M parameter))
  have himageCompact : IsCompact
      ((fun joint ↦
        (pairRestriction (domain := domain) M parameter joint).2) ''
          admissible) :=
    hadmissibleClosed.isCompact.image
      (continuous_snd.comp
        (continuous_pairRestriction (domain := domain) M parameter))
  rw [← show
      ((fun joint ↦
        (pairRestriction (domain := domain) M parameter joint).2) ''
          admissible) =
        { type | intrinsicNNDist center type ≤ radius } by
    ext type
    constructor
    · rintro ⟨joint, ⟨hleft, hcost⟩, hright⟩
      let extension : JointExtension center type :=
        ⟨joint, Prod.ext hleft hright⟩
      exact (intrinsicNNDist_le_cost center type extension).trans hcost
    · intro hdistance
      obtain ⟨extension, hcost⟩ :=
        exists_jointExtension_cost_eq_intrinsicNNDist center type
      refine ⟨extension.1, ?_, ?_⟩
      · exact ⟨congrArg Prod.fst extension.2,
          hcost.trans_le hdistance⟩
      · exact congrArg Prod.snd extension.2]
  exact himageCompact.isClosed

/-- A sequence is Cauchy for the intrinsic type distance, stated without
installing the metric topology on the logic-topological type space. -/
def IntrinsicCauchySequence
    (types : ℕ → CompleteTypeSpace M parameter domain) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
    (intrinsicNNDist (types m) (types n) : ℝ) < ε

/-- Every intrinsic-Cauchy sequence has an intrinsic-distance limit.  Compact
logic topology supplies a cluster point; closed intrinsic balls turn that
cluster point into a metric limit. -/
theorem exists_intrinsicLimit_of_cauchy
    (types : ℕ → CompleteTypeSpace M parameter domain)
    (hcauchy : IntrinsicCauchySequence types) :
    ∃ limit, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
      (intrinsicNNDist (types n) limit : ℝ) < ε := by
  obtain ⟨limit, hcluster⟩ :=
    exists_clusterPt_of_compactSpace (Filter.map types atTop)
  refine ⟨limit, ?_⟩
  intro ε hε
  let radius : ℝ≥0 := ⟨ε / 2, le_of_lt (half_pos hε)⟩
  obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
  have heventually : ∀ᶠ n in atTop,
      types n ∈ { type | intrinsicNNDist (types N) type ≤ radius } := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact_mod_cast (hN N le_rfl n hn).le
  have hlimitBall : intrinsicNNDist (types N) limit ≤ radius :=
    (isClosed_intrinsicNNDist_le (types N) radius).mem_of_mapClusterPt
      hcluster heventually
  refine ⟨N, fun n hn ↦ ?_⟩
  have htriangle := intrinsicNNDist_triangle (types n) (types N) limit
  have hfirst : (intrinsicNNDist (types n) (types N) : ℝ) < ε / 2 :=
    hN n hn N le_rfl
  have hsecond : (intrinsicNNDist (types N) limit : ℝ) ≤ ε / 2 := by
    exact_mod_cast hlimitBall
  have htriangleReal : (intrinsicNNDist (types n) limit : ℝ) ≤
      (intrinsicNNDist (types n) (types N) : ℝ) +
        (intrinsicNNDist (types N) limit : ℝ) := by
    exact_mod_cast htriangle
  exact htriangleReal.trans_lt
    ((add_lt_add_of_lt_of_le hfirst hsecond).trans_eq (add_halves ε))

/-- The intrinsic-metric presentation of a complete type space.  Its topology
is the metric topology; the wrapped `CompleteTypeSpace` retains the logic
topology. -/
structure IntrinsicTypeSpace where
  toCompleteTypeSpace : CompleteTypeSpace M parameter domain

namespace IntrinsicTypeSpace

instance : Coe (IntrinsicTypeSpace (M := M) (parameter := parameter)
    (domain := domain)) (CompleteTypeSpace M parameter domain) :=
  ⟨toCompleteTypeSpace⟩

@[ext]
theorem ext {first second : IntrinsicTypeSpace (M := M)
    (parameter := parameter) (domain := domain)}
    (h : first.toCompleteTypeSpace = second.toCompleteTypeSpace) :
    first = second := by
  cases first
  cases second
  cases h
  rfl

instance metricSpace : MetricSpace
    (IntrinsicTypeSpace (M := M) (parameter := parameter) (domain := domain)) where
  dist first second :=
    intrinsicNNDist first.toCompleteTypeSpace second.toCompleteTypeSpace
  dist_self type := by simp
  dist_comm first second := by
    exact_mod_cast intrinsicNNDist_comm
      first.toCompleteTypeSpace second.toCompleteTypeSpace
  dist_triangle first middle last := by
    exact_mod_cast intrinsicNNDist_triangle
      first.toCompleteTypeSpace middle.toCompleteTypeSpace
      last.toCompleteTypeSpace
  eq_of_dist_eq_zero := by
    intro first second hzero
    apply ext
    apply eq_of_intrinsicNNDist_eq_zero
    exact_mod_cast hzero

@[simp]
theorem dist_eq (first second : IntrinsicTypeSpace (M := M)
    (parameter := parameter) (domain := domain)) :
    dist first second =
      intrinsicNNDist first.toCompleteTypeSpace second.toCompleteTypeSpace :=
  rfl

@[simp]
theorem nndist_eq (first second : IntrinsicTypeSpace (M := M)
    (parameter := parameter) (domain := domain)) :
    nndist first second =
      intrinsicNNDist first.toCompleteTypeSpace second.toCompleteTypeSpace := by
  apply NNReal.eq
  rfl

/-- The intrinsic metric on complete types is complete (BBHU Proposition
8.8). -/
instance completeSpace : CompleteSpace
    (IntrinsicTypeSpace (M := M) (parameter := parameter) (domain := domain)) :=
  Metric.complete_of_cauchySeq_tendsto fun types htypes ↦ by
    have hcauchy : IntrinsicCauchySequence
        (fun n ↦ (types n).toCompleteTypeSpace) := by
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp htypes) ε hε
      exact ⟨N, fun m hm n hn ↦ by
        simpa only [dist_eq] using hN m hm n hn⟩
    obtain ⟨limit, hlimit⟩ :=
      exists_intrinsicLimit_of_cauchy
        (fun n ↦ (types n).toCompleteTypeSpace) hcauchy
    refine ⟨⟨limit⟩, Metric.tendsto_atTop.2 ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := hlimit ε hε
    exact ⟨N, fun n hn ↦ by simpa only [dist_eq] using hN n hn⟩

/-- Forgetting the intrinsic metric topology to the compact logic topology is
continuous.  Equivalently, the metric topology refines the logic topology.
-/
theorem continuous_toCompleteTypeSpace : Continuous
    (toCompleteTypeSpace :
      IntrinsicTypeSpace (M := M) (parameter := parameter) (domain := domain) →
        CompleteTypeSpace M parameter domain) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro formula
  have hcontrol : formula.formula.modulus.Controls
      (fun type : IntrinsicTypeSpace (M := M) (parameter := parameter)
          (domain := domain) ↦
        evaluation formula type.toCompleteTypeSpace) := by
    intro first second
    simpa only [nndist_eq] using
      nndist_evaluation_le formula first.toCompleteTypeSpace
        second.toCompleteTypeSpace
  exact hcontrol.uniformContinuous.continuous

end IntrinsicTypeSpace

end CompleteTypeSpace

end

end ContinuousLogic
