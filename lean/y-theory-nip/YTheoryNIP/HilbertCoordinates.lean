import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Coordinate vectors and Hilbert isometries determined by orthonormal families. -/

namespace YTheoryNIP.HilbertCoordinates

open scoped ENNReal RealInnerProductSpace
open Filter

noncomputable section

abbrev L2 (I : Type*) := lp (fun _ : I => ℝ) 2

def unit {I : Type*} (i : I) : L2 I := by
  classical
  exact lp.single 2 i 1

theorem unit_apply {I : Type*} (i j : I) [DecidableEq I] :
    unit i j = if i = j then 1 else 0 := by
  unfold unit
  by_cases h : i = j <;> simp [lp.single_apply, h, eq_comm]

theorem inner_unit {I : Type*} (x : L2 I) (i : I) : ⟪x, unit i⟫ = x i := by
  classical
  rw [unit, lp.inner_single_right]
  have h : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := inner_self_eq_one_of_norm_eq_one (by norm_num)
  calc
    _ = ⟪(x i) • (1 : ℝ), (1 : ℝ)⟫ := by rw [smul_eq_mul, mul_one]
    _ = _ := by rw [real_inner_smul_left, h, mul_one]

theorem unit_orthonormal (I : Type*) : Orthonormal ℝ (unit (I := I)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_unit, unit_apply]

abbrev Coordinates (I J : Type*) := WithLp 2 (L2 I × L2 J)

def row {I J : Type*} (i : I) : Coordinates I J := WithLp.toLp 2 (unit i, 0)
def col {I J : Type*} (j : J) : Coordinates I J := WithLp.toLp 2 (0, unit j)

theorem inner_row {I J : Type*} (x : Coordinates I J) (i : I) :
    ⟪x, row i⟫ = x.fst i := by
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst, unit i⟫ + ⟪x.snd, (0 : L2 J)⟫ = _
  rw [inner_zero_right, add_zero, inner_unit]

theorem inner_col {I J : Type*} (x : Coordinates I J) (j : J) :
    ⟪x, col j⟫ = x.snd j := by
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst, (0 : L2 I)⟫ + ⟪x.snd, unit j⟫ = _
  rw [inner_zero_right, zero_add, inner_unit]

theorem coordinates_orthonormal (I J : Type*) :
    Orthonormal ℝ (Sum.elim (row : I → Coordinates I J) col) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | j) (k | l)
  · change ⟪row (J := J) i, row k⟫ = _
    rw [inner_row]
    simp [row, unit_apply]
  · change ⟪row i, col l⟫ = 0
    rw [inner_col]
    rfl
  · change ⟪col j, row k⟫ = 0
    rw [inner_row]
    rfl
  · change ⟪col (I := I) j, col l⟫ = _
    rw [inner_col]
    simp [col, unit_apply]

theorem span_coordinates (I J : Type*) :
    (Submodule.span ℝ (Set.range (Sum.elim (row : I → Coordinates I J) col))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices (Submodule.span ℝ (Set.range (Sum.elim (row : I → Coordinates I J) col)))ᗮ = ⊥ by
    rw [this, Submodule.bot_orthogonal_eq_top]
  rw [Submodule.eq_bot_iff]
  intro x hx
  have ho (i : I ⊕ J) :
      ⟪x, Sum.elim (row : I → Coordinates I J) col i⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> apply Subtype.ext <;> funext i
  · exact (inner_row x i).symm.trans (ho (.inl i))
  · exact (inner_col x i).symm.trans (ho (.inr i))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def synthesize {I : Type*} {v : I → H} (hv : Orthonormal ℝ v) : L2 I →ₗᵢ[ℝ] H :=
  hv.orthogonalFamily.linearIsometry

theorem synthesize_hasSum {I : Type*} {v : I → H} (hv : Orthonormal ℝ v) (x : L2 I) :
    HasSum (fun i => x i • v i) (synthesize hv x) :=
  hv.orthogonalFamily.hasSum_linearIsometry x

/-- Inclusion of a coordinate family by an injection of its index sets. -/
def includeL2 {I J : Type*} (e : I ↪ J) : L2 I →ₗᵢ[ℝ] L2 J :=
  synthesize ((unit_orthonormal J).comp e e.injective)


end
end YTheoryNIP.HilbertCoordinates
