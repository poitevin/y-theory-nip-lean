import YTheoryNIP.StepOneLinearEmbedding
import ContinuousLogic.Elementary.LowenheimSkolem
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Data.NNRat.Encodable

/-! A closed separable elementary hull in the rational Banach-ball language. -/

namespace YTheoryNIP.BanachSkolem

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula Set
open scoped NNReal

noncomputable section

private abbrev L : Signature.{0, 0, 0} := rationalBanachBallSignature

private def pack {n : ℕ} {Γ : Context L n} {r : ℚ≥0} (f : RationalBallFunction Γ r) :
    L.FunctionSymbol := ⟨n, Γ, r, f⟩

private abbrev FunctionCode :=
  (ℚ≥0 × ℚ≥0) ⊕ (ℚ≥0 ⊕ (ℚ≥0 ⊕ ((ℚ≥0 × ℚ≥0) ⊕ (ℚ × ℚ≥0))))

private def decode : FunctionCode → L.FunctionSymbol
  | .inl (r,s) => if h : r ≤ s then pack (.inclusion h) else pack (.zero 0)
  | .inr (.inl r) => pack (.zero r)
  | .inr (.inr (.inl r)) => pack (.neg r)
  | .inr (.inr (.inr (.inl (r,s)))) => pack (.add r s)
  | .inr (.inr (.inr (.inr (q,r)))) => pack (.smul q r)

private instance countable_functions : Countable L.FunctionSymbol :=
  Function.Surjective.countable (f := decode) (by
    rintro ⟨n, Γ, r, f⟩
    change RationalBallFunction Γ r at f
    cases f with
    | inclusion h =>
      rename_i t
      exact ⟨.inl (t,r), dif_pos h⟩
    | zero r => exact ⟨.inr (.inl r), rfl⟩
    | neg r => exact ⟨.inr (.inr (.inl r)), rfl⟩
    | add r s => exact ⟨.inr (.inr (.inr (.inl (r,s)))), rfl⟩
    | smul q r => exact ⟨.inr (.inr (.inr (.inr (q,r)))), rfl⟩)

private instance countable_predicates : Countable L.PredicateSymbol := by
  letI : IsEmpty L.PredicateSymbol := ⟨by rintro ⟨_, _, f⟩; exact nomatch f⟩
  infer_instance

universe u
variable (M : Type u) [NormedAddCommGroup M] [NormedSpace ℝ M]

private abbrev ambient : Structure.{0, 0, 0, u} L :=
  standardRationalBanachBallStructure (E := M)

private abbrev balls := (ambient M).toPrestructure

namespace WithParameters

variable (seed : ∀ r : ℚ≥0, ℕ → RationalNormBall M r)

private def indexing : WitnessIndexing (ambient M) :=
  WitnessIndexing.ofParameters (Parameter := fun _ => ULift.{u} ℕ)
    (fun r n => seed r n.down)

private abbrev hull := (indexing M seed).closedLimitSubstructure

private abbrev carrier (r : ℚ≥0) : Set (RationalNormBall M r) := (hull M seed).carrier r

private theorem carrier_closed (r : ℚ≥0) : IsClosed (carrier M seed r) :=
  isClosed_closure

private def hullEmbedding :
    ElementaryEmbedding (hull M seed).toPrestructure (balls M) :=
  (indexing M seed).closedLimitElementaryEmbedding

private theorem include_mem {r s : ℚ≥0} (hrs : r ≤ s)
    {x : RationalNormBall M r} (hx : x ∈ carrier M seed r) :
    rationalBallInclusion hrs x ∈ carrier M seed s :=
  (hull M seed).function_mem (RationalBallFunction.inclusion hrs) (fun _ => ⟨x, hx⟩)

/-- A vector belongs to the hull if some rational-ball representative belongs to it. -/
private def points : Set M :=
  {x | ∃ (r : ℚ≥0) (hr : ‖x‖ ≤ (r : ℝ)), (⟨x, hr⟩ : RationalNormBall M r) ∈ carrier M seed r}

private theorem member_on_ball {r : ℚ≥0} (x : RationalNormBall M r) :
    x.val ∈ points M seed ↔ x ∈ carrier M seed r := by
  refine ⟨?_, fun hx => ⟨r, x.property, hx⟩⟩
  rintro ⟨s, hs, hx⟩
  let t := max s r
  let y : RationalNormBall M t := rationalBallInclusion (le_max_left s r) ⟨x.val, hs⟩
  have hy : y ∈ carrier M seed t := include_mem M seed (le_max_left s r) hx
  have hxy : rationalBallInclusion (le_max_right s r) x = y := Subtype.ext rfl
  let Γ : Context L 1 := fun _ => t
  let ψ : Formula L (Context.cons r Γ) :=
    .distance (.func (.inclusion (le_max_right s r)) (fun _ => .variable (.ofIndex 0)))
      (.variable (.ofIndex 1))
  let a : (hull M seed).toPrestructure.Assignment Γ := fun _ => ⟨y, hy⟩
  let f := hullEmbedding M seed
  have hz : ((ψ.iInf r).realize (balls M) (f.toEmbedding.mapAssignment a) : ℝ) = 0 := by
    have hle := iInf_le (fun z : RationalNormBall M r =>
      ψ.realize (balls M) (Fin.cons z (f.toEmbedding.mapAssignment a))) x
    have hself : ψ.realize (balls M) (Fin.cons x (f.toEmbedding.mapAssignment a)) = trueValue := by
      apply Subtype.ext
      change (normalizedDistance (balls M) t (rationalBallInclusion (le_max_right s r) x) y : ℝ) = 0
      rw [hxy, normalizedDistance_coe, nndist_self, zero_div, NNReal.coe_zero]
    rw [hself] at hle
    have hn := ((ψ.iInf r).realize (balls M) (f.toEmbedding.mapAssignment a)).property.1
    exact le_antisymm (show _ ≤ (trueValue : ℝ) from hle) hn
  apply (carrier_closed M seed r).closure_eq ▸ Metric.mem_closure_iff.mpr ?_
  intro ε hε
  have ht : 0 < (L.metricBound t : ℝ) := by exact_mod_cast L.metricBound_pos t
  obtain ⟨v, hv⟩ := (f.hasApproximateQuantifierWitnesses ψ a (ε / (L.metricBound t : ℝ))
    (div_pos hε ht)).1
  rw [hz, zero_add] at hv
  change (normalizedDistance (balls M) t (rationalBallInclusion (le_max_right s r) v.val) y : ℝ) <
    ε / (L.metricBound t : ℝ) at hv
  rw [normalizedDistance_coe, NNReal.coe_div, coe_nndist] at hv
  refine ⟨v.val, v.property, ?_⟩
  rw [dist_comm]
  exact (div_lt_div_iff_of_pos_right ht).mp hv

private theorem points_closed : IsClosed (points M seed) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨r, _, hr⟩ := existsBall (‖x‖ + 1 : ℝ)
  have hx' : ‖x‖ + 1 ≤ (r : ℝ) := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hr)
  let a : RationalNormBall M r := ⟨x, by linarith⟩
  apply (member_on_ball M seed a).mpr
  apply (carrier_closed M seed r).closure_eq ▸ Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx (min ε 1) (lt_min hε zero_lt_one)
  have hy' : ‖y‖ ≤ (r : ℝ) := by
    have hnorm := norm_sub_norm_le y x
    have hd : ‖y - x‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact hdist.trans_le (min_le_right _ _)
    linarith
  exact ⟨⟨y, hy'⟩, (member_on_ball M seed ⟨y, hy'⟩).mp hy, hdist.trans_le (min_le_left _ _)⟩

private theorem points_rat_smul {x : M} (hx : x ∈ points M seed) (q : ℚ) :
    (q : ℝ) • x ∈ points M seed := by
  obtain ⟨r, hr, hx⟩ := hx
  let z := rationalBallSmul q r (⟨x, hr⟩ : RationalNormBall M r)
  exact ⟨q.nnabs * r, z.property,
    (hull M seed).function_mem (RationalBallFunction.smul q r) (fun _ => ⟨⟨x, hr⟩, hx⟩)⟩

/-- The real Banach subspace underlying the closed elementary hull. -/
def subspace : Submodule ℝ M where
  carrier := points M seed
  zero_mem' := by
    exact ⟨0, by simp, (hull M seed).function_mem (RationalBallFunction.zero 0) (fun i => i.elim0)⟩
  add_mem' {x y} hx hy := by
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    let args : (hull M seed).toPrestructure.Assignment (![r,s] : Context L 2) :=
      Fin.cons ⟨⟨x,hr⟩, hx⟩ (Fin.cons ⟨⟨y,hs⟩,hy⟩ (fun i => i.elim0))
    let z := rationalBallAddTuple r s ((hull M seed).inclusion.mapAssignment args)
    exact ⟨r + s, z.property, (hull M seed).function_mem (RationalBallFunction.add r s) args⟩
  smul_mem' r x hx := by
    apply isClosed_property (Rat.denseRange_cast (𝕜 := ℝ))
      ((points_closed M seed).preimage (continuous_id.smul continuous_const)) (points_rat_smul M seed hx) r

theorem subspace_closed : IsClosed (subspace M seed : Set M) := points_closed M seed

theorem subspace_complete [CompleteSpace M] : CompleteSpace (subspace M seed) :=
  (subspace_closed M seed).completeSpace_coe

theorem subspace_separable : TopologicalSpace.SeparableSpace (subspace M seed) := by
  have h (r : ℚ≥0) : TopologicalSpace.IsSeparable
      (Set.range (fun x : (hull M seed).toPrestructure.Carrier r => x.val.val)) := by
    letI : Countable L.SortType := inferInstanceAs (Countable ℚ≥0)
    letI : ∀ r, Countable ((indexing M seed).Index r) :=
      fun r => WitnessIndexing.countable_ofParameters_index (M := ambient M) (fun r (n : ULift.{u} ℕ) => seed r n.down) r
    have hs : TopologicalSpace.SeparableSpace ((hull M seed).toPrestructure.Carrier r) :=
      (indexing M seed).closedLimitSeparableSpace_of_countableSignature r
    have hu : TopologicalSpace.IsSeparable (univ : Set ((hull M seed).toPrestructure.Carrier r)) :=
      TopologicalSpace.isSeparable_univ_iff.mpr hs
    rw [← Set.image_univ]
    exact hu.image (continuous_subtype_val.comp continuous_subtype_val)
  have he : (subspace M seed : Set M) =
      ⋃ r : ℚ≥0, Set.range (fun x : (hull M seed).toPrestructure.Carrier r => x.val.val) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr, hx⟩
      exact ⟨r, ⟨⟨⟨x, hr⟩, hx⟩, rfl⟩⟩
    · rintro ⟨r, y, hy⟩
      rw [← hy]
      exact ⟨r, y.val.property, y.property⟩
  exact (he ▸ TopologicalSpace.IsSeparable.iUnion h).separableSpace

private def ballIso : ContinuousLogic.Isomorphism (balls (subspace M seed)) (hull M seed).toPrestructure where
  toFun r x := ⟨⟨x.val.val, x.property⟩,
    (member_on_ball M seed ⟨x.val.val, x.property⟩).mp x.val.property⟩
  isometry r := Isometry.of_dist_eq fun _ _ => rfl
  map_function := by
    intro n Γ r f a
    apply Subtype.ext
    apply Subtype.ext
    cases f <;> rfl
  map_predicate := nofun
  bijective r := by
    constructor
    · intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : (hull M seed).toPrestructure.Carrier r => x.val.val) h))
    · intro a
      exact ⟨⟨⟨a.val.val, (member_on_ball M seed a.val).mpr a.property⟩, a.val.property⟩, rfl⟩

/-- The usual Banach-ball structure of the closed separable subspace embeds elementarily. -/
def subspaceElementary : ElementaryEmbedding (balls (subspace M seed)) (balls M) :=
  (hullEmbedding M seed).comp (ElementaryEmbedding.ofIsomorphism (ballIso M seed))

theorem subspaceElementary_apply (r : ℚ≥0) (x : RationalNormBall (subspace M seed) r) :
    (subspaceElementary M seed r x).val = x.val.val := rfl

theorem seed_mem (r : ℚ≥0) (n : ℕ) : (seed r n).val ∈ subspace M seed := by
  apply (member_on_ball M seed (seed r n)).mpr
  exact (indexing M seed).initial_point_mem_closedLimitSubstructure r (Sum.inl (ULift.up n))

end WithParameters

private def zeroSeed (r : ℚ≥0) (_ : ℕ) : RationalNormBall M r :=
  rationalBallZero (E := M) r

abbrev subspace := WithParameters.subspace M (zeroSeed M)

theorem subspace_closed : IsClosed (subspace M : Set M) :=
  WithParameters.subspace_closed M (zeroSeed M)

theorem subspace_complete [CompleteSpace M] : CompleteSpace (subspace M) :=
  WithParameters.subspace_complete M (zeroSeed M)

theorem subspace_separable : TopologicalSpace.SeparableSpace (subspace M) :=
  WithParameters.subspace_separable M (zeroSeed M)

def subspaceElementary : ElementaryEmbedding (balls (subspace M)) (balls M) :=
  WithParameters.subspaceElementary M (zeroSeed M)

theorem subspaceElementary_apply (r : ℚ≥0) (x : RationalNormBall (subspace M) r) :
    (subspaceElementary M r x).val = x.val.val := rfl

end
end YTheoryNIP.BanachSkolem
