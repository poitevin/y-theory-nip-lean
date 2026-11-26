import YTheoryNIP.RecoveredBanach
import ContinuousLogic.Examples.BanachBallElementary

/-! A pure rational-ball embedding of actual Banach spaces determines a
linear isometry on the whole ambient spaces. -/

namespace YTheoryNIP.StepOne

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal

noncomputable section

variable {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] (f : Embedding (banachModel M) (banachModel N))

omit [NormedSpace ℝ M] in
private theorem exists_radius (x : M) : ∃ R : ℚ≥0, ‖x‖ ≤ (R : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact ⟨n, by exact_mod_cast hn⟩

private def globalMap (x : M) : N :=
  let R := Classical.choose (exists_radius x)
  (f.toFun R ⟨x, Classical.choose_spec (exists_radius x)⟩ : RationalNormBall N R).val

private theorem ball_map_coherent {r s : ℚ≥0} (h : r ≤ s) (x : RationalNormBall M r) :
    (f.toFun s (rationalBallInclusion h x) : RationalNormBall N s).val =
      (f.toFun r x : RationalNormBall N r).val :=
  congrArg Subtype.val (f.map_function (RationalBallFunction.inclusion h) (fun _ => x))

private theorem globalMap_on_ball (R : ℚ≥0) (x : RationalNormBall M R) :
    globalMap f x.val = (f.toFun R x : RationalNormBall N R).val := by
  let S := Classical.choose (exists_radius x.val)
  let a : RationalNormBall M S := ⟨x.val, Classical.choose_spec (exists_radius x.val)⟩
  change (f.toFun S a : RationalNormBall N S).val = (f.toFun R x : RationalNormBall N R).val
  exact (ball_map_coherent f (le_max_right R S) a).symm.trans
    (ball_map_coherent f (le_max_left R S) x)

private theorem globalMap_isometry : Isometry (globalMap f) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨r, hr⟩ := exists_radius x
  obtain ⟨s, hs⟩ := exists_radius y
  have hr' : ‖x‖ ≤ ((max r s : ℚ≥0) : ℝ) :=
    hr.trans (by exact_mod_cast le_max_left r s)
  have hs' : ‖y‖ ≤ ((max r s : ℚ≥0) : ℝ) :=
    hs.trans (by exact_mod_cast le_max_right r s)
  let a : RationalNormBall M (max r s) := ⟨x, hr'⟩
  let b : RationalNormBall M (max r s) := ⟨y, hs'⟩
  change dist (globalMap f a.val) (globalMap f b.val) = dist a b
  rw [globalMap_on_ball, globalMap_on_ball]
  let t : ℚ≥0 := max r s
  exact (f.isometry t).dist_eq a b

private theorem globalMap_add (x y : M) : globalMap f (x + y) = globalMap f x + globalMap f y := by
  obtain ⟨r, hr⟩ := exists_radius x
  obtain ⟨s, hs⟩ := exists_radius y
  let a : Assignment (RationalNormBall M) (![r, s] : Context language 2) :=
    Fin.cons ⟨x, hr⟩ (Fin.cons ⟨y, hs⟩ (fun i => i.elim0))
  let b := rationalBallAddTuple r s a
  change globalMap f b.val = globalMap f (a 0).val + globalMap f (a 1).val
  rw [globalMap_on_ball, globalMap_on_ball, globalMap_on_ball]
  exact congrArg Subtype.val (f.map_function (RationalBallFunction.add r s) a)

private theorem globalMap_rat_smul (q : ℚ) (x : M) :
    globalMap f ((q : ℝ) • x) = (q : ℝ) • globalMap f x := by
  obtain ⟨r, hr⟩ := exists_radius x
  let a : RationalNormBall M r := ⟨x, hr⟩
  change globalMap f (rationalBallSmul q r a).val = (q : ℝ) • globalMap f a.val
  rw [globalMap_on_ball, globalMap_on_ball]
  exact congrArg Subtype.val (f.map_function (RationalBallFunction.smul q r) (fun _ => a))

/-- Recover the unbounded real linear isometry from the typed sort maps. -/
def linearIsometryOfBallEmbedding : M →ₗᵢ[ℝ] N where
  toFun := globalMap f
  map_add' := globalMap_add f
  map_smul' := by
    intro r x
    apply isClosed_property (Rat.denseRange_cast (𝕜 := ℝ))
      (isClosed_eq ((globalMap_isometry f).continuous.comp (continuous_id.smul continuous_const))
        (continuous_id.smul continuous_const)) (fun q => globalMap_rat_smul f q x) r
  norm_map' x := by
    have hz : globalMap f 0 = 0 := by simpa using globalMap_rat_smul f 0 x
    have h := (globalMap_isometry f).dist_eq x 0
    simpa [hz] using h

theorem linearIsometryOfBallEmbedding_on_ball (R : ℚ≥0) (x : RationalNormBall M R) :
    linearIsometryOfBallEmbedding f x.val = (f.toFun R x : RationalNormBall N R).val :=
  globalMap_on_ball f R x

end
end YTheoryNIP.StepOne
