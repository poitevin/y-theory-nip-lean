import YTheoryNIP.PrimeOrbits
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Bounded norm profiles and their pointwise closure. -/

namespace YTheoryNIP.BoundedNormTypes

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open Filter Set Topology NormFormula BanachUltrapower UltrapowerMaps
open scoped NNReal

noncomputable section

universe u

abbrev Ball (E : Type*) [NormedAddCommGroup E] := RationalNormBall E 1

variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def rawProfile (y : Ball E) (x : Ball E) : ℝ := ‖x.val + y.val‖

def pointwiseTypes (E : Type*) [NormedAddCommGroup E] : Set (Ball E → ℝ) :=
  closure (Set.range (rawProfile (E := E)))

omit [NormedSpace ℝ E] in
/-- The ambient product-of-reals closure stays in the manuscript's closed cube. -/
theorem pointwiseTypes_range {p : Ball E → ℝ} (hp : p ∈ pointwiseTypes E) (x : Ball E) :
    p x ∈ Set.Icc (0 : ℝ) 2 := by
  have hc : IsClosed {q : Ball E → ℝ | q x ∈ Set.Icc (0 : ℝ) 2} :=
    isClosed_Icc.preimage (continuous_apply x)
  apply hc.closure_subset_iff.mpr ?_ hp
  rintro _ ⟨y,rfl⟩
  refine ⟨norm_nonneg _, (norm_add_le _ _).trans ?_⟩
  have hx := x.property
  have hy := y.property
  norm_num at hx hy
  linarith

/-- The pointwise closure, equipped with the uniform metric on bounded functions. -/
def Types (E : Type*) [NormedAddCommGroup E] :=
  {p : BoundedContinuousFunction (Ball E) ℝ // (p : Ball E → ℝ) ∈ pointwiseTypes E}

instance : MetricSpace (Types E) := inferInstanceAs (MetricSpace (Subtype _))

omit [NormedSpace ℝ E] in
theorem dist_eq_uniform (p q : Types E) :
    dist p q = ⨆ x : Ball E, |p.val x - q.val x| := by
  change dist p.val q.val = _
  rw [BoundedContinuousFunction.dist_eq_iSup]
  simp only [Real.dist_eq]

instance [TopologicalSpace.SeparableSpace (BoundedContinuousFunction (Ball E) ℝ)] : TopologicalSpace.SeparableSpace (Types E) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (Subtype _))

def profile (f : E →ₗᵢ[ℝ] F) (y : Ball F) : BoundedContinuousFunction (Ball E) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ‖f x.val + y.val‖)
    ((f.continuous.comp continuous_subtype_val).add continuous_const).norm 2 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine (norm_add_le _ _).trans ?_
      rw [f.norm_map]
      have hx := x.property
      have hy := y.property
      norm_num at hx hy
      linarith)

theorem profile_apply (f : E →ₗᵢ[ℝ] F) (y : Ball F) (x : Ball E) :
    profile f y x = ‖f x.val + y.val‖ := rfl

theorem profile_lipschitz (f : E →ₗᵢ[ℝ] F) : LipschitzWith 1 (profile f) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [NNReal.coe_one, one_mul]
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro x
  change dist ‖f x.val + y.val‖ ‖f x.val + z.val‖ ≤ dist y.val z.val
  exact (dist_norm_norm_le _ _).trans_eq ((dist_eq_norm _ _).symm.trans (dist_add_left _ _ _))

omit [NormedSpace ℝ E] in
private theorem profileLimit {p : Ball E → ℝ} (hp : p ∈ pointwiseTypes E) :
    ∃ U : Ultrafilter (Ball E), Tendsto rawProfile (U : Filter (Ball E)) (𝓝 p) := by
  let l := comap (rawProfile (E := E)) (𝓝 p)
  have hl : NeBot l := by
    rw [comap_neBot_iff]
    intro s hs
    obtain ⟨y,hy,hrs⟩ := mem_closure_iff_nhds.mp hp s hs
    obtain ⟨z,rfl⟩ := hrs
    exact ⟨z,hy⟩
  letI : NeBot l := hl
  refine ⟨Ultrafilter.of l, tendsto_iff_comap.mpr ?_⟩
  exact Ultrafilter.of_le l

/-- Every pointwise type has a unit-ball realizer in an analytic ultrapower
with its rational-ball diagonal elementary embedding. -/
theorem realize_ultrapower {p : Ball E → ℝ} (hp : p ∈ pointwiseTypes E) :
    ∃ (U : Ultrafilter (Ball E)) (y : Ball (BanachUltrapower U E)),
      ∀ x : Ball E, ‖diagonal U x.val + y.val‖ = p x := by
  obtain ⟨U,hU⟩ := profileLimit hp
  let b := boundedFamily (fun w : Ball E => w.val) 1 (fun w => by simpa using w.property)
  refine ⟨U,⟨ofBounded U b,norm_ofBounded_le U b (.of_forall fun w => by simpa using w.property)⟩,fun x => ?_⟩
  have hx := tendsto_pi_nhds.mp hU x
  let a := boundedFamily (fun _ : Ball E => x.val) ‖x.val‖ (fun _ => le_rfl)
  have hn := tendsto_norm_ofBounded U (a+b)
  rw [ofBounded_add] at hn
  exact tendsto_nhds_unique hn hx

/-- Every function in the raw pointwise closure is bounded and continuous. -/
theorem exists_boundedProfile {p : Ball E → ℝ} (hp : p ∈ pointwiseTypes E) :
    ∃ q : Types E, (q.val : Ball E → ℝ) = p := by
  obtain ⟨U,y,hy⟩ := realize_ultrapower hp
  let q := profile (diagonalIsometry U) y
  have hq : (q : Ball E → ℝ) = p := funext hy
  exact ⟨⟨q,hq ▸ hp⟩,hq⟩

private def pull (e : E ≃ₗᵢ[ℝ] F) (p : Types F) : Types E := by
  let j := rationalNormBallMap e.toLinearIsometry (1 : ℚ≥0)
  have hj : Isometry j := Isometry.of_dist_eq fun x y => e.isometry.dist_eq x.val y.val
  let q : BoundedContinuousFunction (Ball E) ℝ := p.val.compContinuous ⟨j,hj.continuous⟩
  let pre (f : Ball F → ℝ) (x : Ball E) := f (j x)
  have hc : Continuous pre := continuous_pi fun x => continuous_apply (j x)
  have hmaps : pre '' Set.range (rawProfile (E := F)) ⊆ Set.range (rawProfile (E := E)) := by
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    refine ⟨rationalNormBallMap e.symm.toLinearIsometry 1 y,funext fun x => ?_⟩
    change ‖x.val + e.symm y.val‖ = ‖e x.val + y.val‖
    rw [← e.norm_map (x.val + e.symm y.val), map_add, e.apply_symm_apply]
  exact ⟨q, closure_mono hmaps (mem_closure_image hc.continuousAt p.property)⟩

private theorem pull_symm (e : E ≃ₗᵢ[ℝ] F) (p : Types F) :
    pull e.symm (pull e p) = p := by
  apply Subtype.ext
  ext x
  have h : rationalNormBallMap e.toLinearIsometry 1
      (rationalNormBallMap e.symm.toLinearIsometry 1 x) = x :=
    Subtype.ext (e.apply_symm_apply x.val)
  exact congrArg p.val h

/-- The uniform type metric is invariant under surjective real-linear isometries. -/
def typesIso (e : E ≃ₗᵢ[ℝ] F) : Types F ≃ᵢ Types E where
  toFun := pull e
  invFun := pull e.symm
  left_inv := pull_symm e
  right_inv := pull_symm e.symm
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    apply le_antisymm
    · change dist (pull e a).val (pull e b).val ≤ dist a.val b.val
      apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
      intro x
      exact BoundedContinuousFunction.dist_coe_le_dist (f := a.val) (g := b.val)
        (rationalNormBallMap e.toLinearIsometry 1 x)
    · change dist a.val b.val ≤ dist (pull e a).val (pull e b).val
      apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
      intro x
      let y := rationalNormBallMap e.symm.toLinearIsometry 1 x
      have h : rationalNormBallMap e.toLinearIsometry 1 y = x :=
        Subtype.ext (e.apply_symm_apply x.val)
      have hh := BoundedContinuousFunction.dist_coe_le_dist (f := (pull e a).val) (g := (pull e b).val) y
      change dist (a.val (rationalNormBallMap e.toLinearIsometry 1 y))
        (b.val (rationalNormBallMap e.toLinearIsometry 1 y)) ≤ _ at hh
      rwa [h] at hh

/-- Transport evaluates at the image of the original unit-ball point. -/
theorem typesIso_apply (e : E ≃ₗᵢ[ℝ] F) (p : Types F) (x : Ball E) :
    (typesIso e p).val x = p.val (rationalNormBallMap e.toLinearIsometry 1 x) := rfl

section SeparableRealization

private instance (r : ℚ≥0) : Nonempty (RationalNormBall E r) :=
  ⟨rationalBallZero r⟩

private def hulledSeed [TopologicalSpace.SeparableSpace E] {U : Ultrafilter (Ball E)} (y : Ball (BanachUltrapower U E))
    (r : ℚ≥0) : ℕ → RationalNormBall (BanachUltrapower U E) r
  | 0 => if h : r = 1 then h.symm ▸ y else rationalBallZero r
  | n + 1 => BanachBallPower.diagonalElementary U E r (TopologicalSpace.denseSeq (RationalNormBall E r) n)

/-- A bounded norm type is realized in a classified separable extension
of a separable model, with the original unit ball included elementarily. -/
theorem realize_presentation [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hE : Theory.Models theoryY (banachModel E)) (p : Types E) :
    ∃ (P : Classification.Presentation)
      (e : ElementaryEmbedding (banachModel.{u,0} E) (banachModel.{0,0} P.Space)) (y : Ball P.Space),
      ∀ x : Ball E, ‖(e (1 : ℚ≥0) x).val + y.val‖ = p.val x := by
  obtain ⟨U,y,hy⟩ := realize_ultrapower p.property
  let Z := BanachUltrapower U E
  let seed := hulledSeed y
  let N := BanachSkolem.WithParameters.subspace Z seed
  let g := BanachSkolem.WithParameters.subspaceElementary Z seed
  let f := BanachBallPower.diagonalElementary U E
  have hn := BanachSkolem.WithParameters.subspace_complete Z seed
  have hs := BanachSkolem.WithParameters.subspace_separable Z seed
  have hx (r : ℚ≥0) (x : RationalNormBall E r) : (f r x).val ∈ N := by
    let d := TopologicalSpace.denseSeq (RationalNormBall E r)
    apply isClosed_property (TopologicalSpace.denseRange_denseSeq (RationalNormBall E r))
      ((BanachSkolem.WithParameters.subspace_closed Z seed).preimage
        (continuous_subtype_val.comp (f.isometry r).continuous)) ?_ x
    intro k
    exact BanachSkolem.WithParameters.seed_mem Z seed r (k+1)
  have hy' : y.val ∈ N := by
    have h := BanachSkolem.WithParameters.seed_mem Z seed 1 0
    simpa [seed,hulledSeed] using h
  have hf (r : ℚ≥0) (x : RationalNormBall E r) : ∃ y, g r y = f r x :=
    ⟨⟨⟨(f r x).val,hx r x⟩,(f r x).property⟩,Subtype.ext rfl⟩
  let e₀ := PrimeOrbits.factor
    (A := PrimeOrbits.structureOf E) (B := PrimeOrbits.structureOf N) (C := PrimeOrbits.structureOf Z)
    g f hf
  have hm := (g.models_iff theoryY).mpr ((f.models_iff theoryY).mp hE)
  obtain ⟨P,⟨iso⟩⟩ := @PrimeModel.exists_presentation_of_separable N _ _ hn hs hm
  let E₀ := BanachBallPower.ballElementaryOfEquiv iso.symm
  let y₀ : Ball N := ⟨⟨y.val,hy'⟩,y.property⟩
  refine ⟨P,E₀.comp e₀,E₀ (1 : ℚ≥0) y₀,fun x => ?_⟩
  have h : g (1 : ℚ≥0) (e₀ (1 : ℚ≥0) x) = f (1 : ℚ≥0) x := PrimeOrbits.factor_apply g f hf _ _
  have hz := congrArg Subtype.val h
  change (e₀ (1 : ℚ≥0) x).val.val = (f (1 : ℚ≥0) x).val at hz
  change ‖iso.symm (e₀ (1 : ℚ≥0) x).val + iso.symm y₀.val‖ = _
  rw [← map_add, LinearIsometryEquiv.norm_map]
  change ‖(e₀ (1 : ℚ≥0) x).val.val + y.val‖ = _
  rw [hz, BanachBallPower.diagonalElementary_val]
  exact hy x

end SeparableRealization

end
end YTheoryNIP.BoundedNormTypes
