import YTheoryNIP.StepTwoSpan
import YTheoryNIP.CoordinateSeminorm

/-! The coordinate Hilbert isometry and the kernel of the half-graph seminorm. -/

namespace YTheoryNIP.StepTwo

open ContinuousLogic IntrinsicFormula StepOne Filter
open NormFormula NormFormula.HalfGraph
open scoped RealInnerProductSpace NNReal ENNReal Topology

noncomputable section

variable {Ω M : Type} (U : Ultrafilter Ω) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] (f : ContinuousLogic.ElementaryEmbedding (banachModel M) (analyticPowerPre U))
    (hM : Theory.Models theoryY (banachModel M))

local notation "V" => BanachUltrapower U HilbertSpace
local notation "A" => coordinateSpan U f hM
local notation "J" => indexSet U f hM
local notation "R" => Rows U f hM
local notation "C" => Columns U f hM

/-- The two Hilbert coordinate spaces, with the least column omitted. -/
abbrev CoordinateSpace := WithLp 2 (lp (fun _ : R => ℝ) 2 × lp (fun _ : C => ℝ) 2)

local notation "L" => CoordinateSpace U f hM

private def axis (i : R ⊕ C) : L := by
  classical
  exact i.elim (fun r => WithLp.toLp 2 (lp.single 2 r 1, 0))
    (fun c => WithLp.toLp 2 (0, lp.single 2 c 1))

def coefficient (x : L) : R ⊕ C → ℝ := Sum.elim (fun i => x.fst i) (fun j => x.snd j)

private theorem inner_axis (x : L) (i : R ⊕ C) :
    ⟪x, axis U f hM i⟫ = coefficient U f hM x i := by
  classical
  have hh (r : ℝ) : ⟪r, (1 : ℝ)⟫ = r := by
    have hu : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 :=
      inner_self_eq_one_of_norm_eq_one (by norm_num)
    calc
      _ = ⟪r • (1 : ℝ), (1 : ℝ)⟫ := by rw [smul_eq_mul, mul_one]
      _ = r := by rw [real_inner_smul_left, hu, mul_one]
  cases i <;> simp [axis, coefficient, lp.inner_single_right, hh]

private theorem axis_orthonormal : Orthonormal ℝ (axis U f hM) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | i) (j | j) <;> rw [inner_axis] <;>
    simp [axis, coefficient, lp.single_apply, Pi.single_apply, eq_comm]
  all_goals rfl

private def coordinateBasis : HilbertBasis (R ⊕ C) ℝ L :=
  HilbertBasis.mkOfOrthogonalEqBot (axis_orthonormal U f hM) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz (i : R ⊕ C) : coefficient U f hM x i = 0 :=
      (inner_axis U f hM x i).symm.trans
        ((Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i)))
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact hz (.inl i)
    · apply Subtype.ext
      funext i
      exact hz (.inr i))

private def intoClosedSpan {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (v : ι → X) (i : ι) : (Submodule.span ℝ (Set.range v)).topologicalClosure :=
  ⟨v i, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩

private theorem orthogonal_intoClosedSpan {X ι : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (v : ι → X) :
    (Submodule.span ℝ (Set.range (intoClosedSpan v)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  let W : Submodule ℝ X := Submodule.span ℝ (Set.range v)
  have hj : W ≤ (innerSL ℝ x.val).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  have hw : x.val ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [← innerSL_apply_apply ℝ]
    exact LinearMap.mem_ker.mp (hj hy)
  have hclosure : x.val ∈ W.topologicalClosureᗮ := by
    rwa [Submodule.orthogonal_closure]
  have hself : ⟪x.val, x.val⟫ = 0 :=
    (W.topologicalClosure.mem_orthogonal' x.val).mp hclosure x.val x.property
  apply Subtype.ext
  exact inner_self_eq_zero.mp hself

private theorem spanAxis_orthonormal : Orthonormal ℝ (intoClosedSpan (coordinates U f hM)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact (orthonormal_iff_ite.mp (coordinates_orthonormal U f hM)) i j

private def spanBasis : HilbertBasis (R ⊕ C) ℝ A :=
  @HilbertBasis.mkOfOrthogonalEqBot (R ⊕ C) ℝ _ A _ _
    (coordinateSpan_complete U f hM) (intoClosedSpan (coordinates U f hM))
    (spanAxis_orthonormal U f hM) (orthogonal_intoClosedSpan (coordinates U f hM))

/-- The coordinate Hilbert isometry onto the closed recovered span. -/
def coordinateIso : L ≃ₗᵢ[ℝ] A :=
  (coordinateBasis U f hM).repr.trans (spanBasis U f hM).repr.symm

theorem inner_coordinateIso (x : L) (i : R ⊕ C) :
    ⟪(coordinateIso U f hM x).val, coordinates U f hM i⟫ = coefficient U f hM x i := by
  have hs : ⇑(spanBasis U f hM) = intoClosedSpan (coordinates U f hM) := by
    exact @HilbertBasis.coe_mkOfOrthogonalEqBot (R ⊕ C) ℝ _ A _ _
      (coordinateSpan_complete U f hM) (intoClosedSpan (coordinates U f hM))
      (spanAxis_orthonormal U f hM) (orthogonal_intoClosedSpan (coordinates U f hM))
  have hc : ⇑(coordinateBasis U f hM) = axis U f hM :=
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  calc
    _ = (spanBasis U f hM).repr (coordinateIso U f hM x) i := by
      rw [HilbertBasis.repr_apply_apply, hs]
      exact real_inner_comm _ _
    _ = (coordinateBasis U f hM).repr x i := by
      change (spanBasis U f hM).repr ((spanBasis U f hM).repr.symm
        ((coordinateBasis U f hM).repr x)) i = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    _ = _ := by
      rw [HilbertBasis.repr_apply_apply, hc, real_inner_comm, inner_axis]

def rowOf (e : Pairs U f hM) : R := ⟨e.val.row, e.property.1⟩
def columnOf (e : Pairs U f hM) : C := ⟨e.val.col, e.property.2, bot_lt_of_lt e.val.row_lt_col⟩

private def pairIndices (e : Pairs U f hM) : R × C := (rowOf U f hM e, columnOf U f hM e)

def coordinateSum (e : Pairs U f hM) (x : L) : ℝ :=
  CoordinateSeminorm.coordinate (pairIndices U f hM) e x

/-- The half-graph seminorm `qJ` on the coordinate space. -/
def qJ : Seminorm ℝ L := CoordinateSeminorm.seminorm (pairIndices U f hM)

theorem qJ_apply (x : L) : qJ U f hM x = ⨆ e, |coordinateSum U f hM e x| :=
  CoordinateSeminorm.seminorm_apply _ x

theorem coordinateSum_le_qJ (e : Pairs U f hM) (x : L) :
    |coordinateSum U f hM e x| ≤ qJ U f hM x :=
  CoordinateSeminorm.abs_coordinate_le _ e x

theorem qJ_le (x : L) : qJ U f hM x ≤ 2 * ‖x‖ := by
  let g := embeddedCells U f hM
  letI : Nonempty (Pairs U f hM) :=
    ⟨⟨CellGraph.corner, bot_mem_recoveredIndices g, firstSuccessor_mem_recoveredIndices g⟩⟩
  exact CoordinateSeminorm.seminorm_le _ x

variable [TopologicalSpace.SeparableSpace M]

theorem qJ_eq_intrinsic (x : L) :
    qJ U f hM x = recover .seminorm (fromImage U f
      ⟨(coordinateIso U f hM x).val, coordinateSpan_le_image U f hM
        (coordinateIso U f hM x).property⟩) := by
  rw [qJ_apply, recover_q_eq_coordinate_sup U f hM, hilbertEmbedding_fromImage]
  congr 1
  funext e
  congr 1
  change coordinateSum U f hM e x = ultraCellCoordinate U (coordinateIso U f hM x).val e.val
  unfold ultraCellCoordinate
  rw [← show coordinates U f hM (.inl (rowOf U f hM e)) = ultraRow U e.val.row from rfl,
    ← show coordinates U f hM (.inr (columnOf U f hM e)) = ultraColumn U e.val.col from rfl,
    inner_coordinateIso, inner_coordinateIso]
  rfl

omit [TopologicalSpace.SeparableSpace M] in
/-- Any two recovered rows have a common strictly larger recovered column. -/
theorem exists_common_column (i k : R) :
    ∃ j : C, i.val < j.val ∧ k.val < j.val := by
  have above (r : R) : ∃ j : C, r.val < j.val := by
    have hr : r.val < Order.succ r.val := Order.lt_succ _
    exact ⟨⟨Order.succ r.val, succ_mem_recoveredIndices (embeddedCells U f hM) r.property,
      bot_lt_of_lt hr⟩, hr⟩
  rcases le_total i.val k.val with hik | hki
  · obtain ⟨j, hj⟩ := above k
    exact ⟨j, hik.trans_lt hj, hj⟩
  · obtain ⟨j, hj⟩ := above i
    exact ⟨j, hj, hki.trans_lt hj⟩

omit [TopologicalSpace.SeparableSpace M] in
/-- A square-summable constant sequence along the initial successor chain is zero. -/
theorem qJ_eq_zero_iff (x : L) : qJ U f hM x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hz (e : Pairs U f hM) : coordinateSum U f hM e x = 0 :=
      abs_eq_zero.mp (le_antisymm ((coordinateSum_le_qJ U f hM e x).trans_eq hx) (abs_nonneg _))
    have hpair (i : R) (j : C) (hij : i.val < j.val) : x.fst i + x.snd j = 0 :=
      hz ⟨⟨i.val, j.val, hij⟩, i.property, j.property.1⟩
    have heq (i k : R) : x.fst i = x.fst k := by
      obtain ⟨j, hi, hk⟩ := exists_common_column U f hM i k
      linarith [hpair i j hi, hpair k j hk]
    let b : R := ⟨⊥, bot_mem_recoveredIndices (embeddedCells U f hM)⟩
    have hchain : ∀ n, IntrinsicGeometry.chain (I := Index U) n ∈ J := by
      intro n
      induction n with
      | zero => exact b.property
      | succ n hn => exact succ_mem_recoveredIndices (embeddedCells U f hM) hn
    let g (n : ℕ) : R := ⟨IntrinsicGeometry.chain n, hchain n⟩
    have hg : Function.Injective g := fun _ _ h =>
      IntrinsicGeometry.chain_strictMono.injective (congrArg Subtype.val h)
    have hs := (lp.memℓp x.fst).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hs' : Summable (fun j : R => ‖x.fst j‖ ^ (2 : ℕ)) := by
      simpa [Real.rpow_natCast] using hs
    have ht := (hs'.comp_injective hg).tendsto_atTop_zero
    change Tendsto (fun n => ‖x.fst (g n)‖ ^ 2) atTop (𝓝 0) at ht
    simp_rw [heq (g _) b] at ht
    have hb := tendsto_nhds_unique tendsto_const_nhds ht
    have hb0 : x.fst b = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hb)
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact (heq i b).trans hb0
    · apply Subtype.ext
      funext j
      have hh := hpair b j j.property.2
      simpa [hb0] using hh
  · rintro rfl
    exact map_zero _

/-- The Hilbert coordinates with the manuscript's augmented norm and the least column omitted. -/
abbrev CoordinateBanach := AugmentedSpace (qJ U f hM)

instance coordinateBanach_complete : CompleteSpace (CoordinateBanach U f hM) :=
  SeminormRenorm.completeSpace _ _ (Real.sqrt (1 + (2 : ℝ)^2))
    (AugmentedSpace.upper (qJ U f hM) (by norm_num) (qJ_le U f hM))


end
end YTheoryNIP.StepTwo
