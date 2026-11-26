import ContinuousLogic.Elementary.TarskiVaught
import ContinuousLogic.Examples.BanachBalls
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Dense Banach-space maps are elementary on rational balls

A real linear isometry induces an exact embedding of the standard rational
Banach-ball structures.  If its range is dense, then its range on every closed
rational ball is dense as well, so the generic dense-range Tarski--Vaught
theorem makes the induced structure embedding elementary.
-/

namespace ContinuousLogic.Examples

open Set

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real linear isometry maps every rational closed ball to the ball of the
same radius. -/
def rationalNormBallMap (f : E →ₗᵢ[ℝ] F) (radius : ℚ≥0) :
    RationalNormBall E radius → RationalNormBall F radius :=
  fun point ↦ ⟨f point, by simpa using point.property⟩

/-- A real linear isometry induces an embedding of the standard rational
Banach-ball structures. -/
noncomputable def standardRationalBanachBallEmbedding
    (f : E →ₗᵢ[ℝ] F) :
    Embedding
      (standardRationalBanachBallStructure (E := E)).toPrestructure
      (standardRationalBanachBallStructure (E := F)).toPrestructure where
  toFun := rationalNormBallMap f
  isometry := fun radius left right ↦ by
    change edist (f left.1) (f right.1) = edist left.1 right.1
    exact f.isometry.edist_eq left.1 right.1
  map_function := by
    intro arity domain codomain symbol arguments
    cases symbol with
    | inclusion h => rfl
    | zero radius =>
        apply Subtype.ext
        change f 0 = 0
        exact f.map_zero
    | neg radius =>
        apply Subtype.ext
        change f (-((arguments 0).1)) = -(f (arguments 0).1)
        exact f.map_neg (arguments 0).1
    | add r s =>
        apply Subtype.ext
        change f ((arguments 0).1 + (arguments 1).1) =
          f (arguments 0).1 + f (arguments 1).1
        exact f.map_add (arguments 0).1 (arguments 1).1
    | smul q r =>
        apply Subtype.ext
        change f ((q : ℝ) • (arguments 0).1) =
          (q : ℝ) • f (arguments 0).1
        exact f.map_smul (q : ℝ) (arguments 0).1
  map_predicate := nofun

/-- Dense range of a linear isometry remains dense after restricting both
spaces to the closed ball of any nonnegative rational radius. -/
theorem denseRange_rationalNormBallMap (f : E →ₗᵢ[ℝ] F)
    (hdense : DenseRange f) (radius : ℚ≥0) :
    DenseRange (rationalNormBallMap f radius) := by
  rw [Metric.denseRange_iff]
  intro point ε hε
  by_cases hradius : radius = 0
  · subst radius
    have hpoint : (point : F) = 0 := by
      apply norm_eq_zero.mp
      have hnorm : ‖(point : F)‖ ≤ 0 := by simpa using point.property
      exact le_antisymm hnorm (norm_nonneg _)
    refine ⟨rationalBallZero (E := E) 0, ?_⟩
    change dist (point : F) (f 0) < ε
    simpa [hpoint] using hε
  · have hradiusReal : ((radius : ℚ≥0) : ℝ) ≠ 0 := by
      exact_mod_cast hradius
    let openBall : Set F := Metric.ball 0 (radius : ℝ)
    have hopenSubset : openBall ⊆ closure (openBall ∩ range f) :=
      hdense.open_subset_closure_inter Metric.isOpen_ball
    have hclosedSubset : Metric.closedBall (0 : F) (radius : ℝ) ⊆
        closure (openBall ∩ range f) := by
      rw [← closure_ball 0 hradiusReal]
      exact closure_minimal hopenSubset isClosed_closure
    have hpointClosed : (point : F) ∈
        Metric.closedBall (0 : F) (radius : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using point.property
    have hpointClosure := hclosedSubset hpointClosed
    rw [Metric.mem_closure_iff] at hpointClosure
    obtain ⟨image, ⟨himageBall, source, rfl⟩, hdist⟩ :=
      hpointClosure ε hε
    have hsource : ‖source‖ ≤ (radius : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, f.norm_map] at himageBall
      exact himageBall.le
    refine ⟨⟨source, hsource⟩, ?_⟩
    exact hdist

/-- A dense real linear isometry induces an elementary embedding between the
standard rational Banach-ball structures. -/
theorem standardRationalBanachBallEmbedding_isElementary
    (f : E →ₗᵢ[ℝ] F) (hdense : DenseRange f) :
    (standardRationalBanachBallEmbedding f).IsElementary := by
  apply (standardRationalBanachBallEmbedding f).isElementary_of_denseRange
  intro radius
  exact denseRange_rationalNormBallMap f hdense radius

/-- Package the dense Banach-ball embedding as an elementary embedding. -/
noncomputable def standardRationalBanachBallElementaryEmbedding
    (f : E →ₗᵢ[ℝ] F) (hdense : DenseRange f) :
    ElementaryEmbedding
      (standardRationalBanachBallStructure (E := E)).toPrestructure
      (standardRationalBanachBallStructure (E := F)).toPrestructure where
  toEmbedding := standardRationalBanachBallEmbedding f
  map_formula := standardRationalBanachBallEmbedding_isElementary f hdense

end ContinuousLogic.Examples
