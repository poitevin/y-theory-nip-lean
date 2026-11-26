import YTheoryNIP.BoundedNormTypes
import YTheoryNIP.ScatteredOrders

/-! The rational-cut witnesses for separated bounded norm types. -/

namespace YTheoryNIP.NormTypeSeparation

open BoundedNormTypes NormFormula OmittedColumn HilbertCoordinates CellGraph
open Set Filter Topology
open scoped NNReal

noncomputable section

variable {I K : Type} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

omit [NoMaxOrder I] in
private theorem coordinate_row (e : Cell I) (i : I) [DecidableEq I] :
    coordinate I e (row i : Space I) = if i = e.row then 1 else 0 := by
  change unit i e.row + (0 : L2 (Columns I)) (pairIndices I e).2 = _
  rw [unit_apply]
  rw [show (0 : L2 (Columns I)) (pairIndices I e).2 = 0 from rfl, add_zero]

omit [NoMaxOrder I] in
private theorem coordinate_col (e : Cell I) (j : Columns I) [DecidableEq (Columns I)] :
    coordinate I e (col j : Space I) = if j = (pairIndices I e).2 then 1 else 0 := by
  change (0 : L2 I) e.row + unit j (pairIndices I e).2 = _
  rw [unit_apply]
  rw [show (0 : L2 I) e.row = 0 from rfl, zero_add]

private instance : Nonempty (Cell I) :=
  let ⟨j,hj⟩ := exists_gt (⊥ : I)
  ⟨⟨⊥,j,hj⟩⟩

private theorem q_row (i : I) : q I (row i) = 1 := by
  classical
  apply le_antisymm
  · rw [q_apply]
    apply ciSup_le
    intro e
    rw [coordinate_row]
    split_ifs <;> norm_num
  · obtain ⟨j,hj⟩ := exists_gt i
    have h := abs_coordinate_le_q I ⟨i,j,hj⟩ (row i)
    rw [coordinate_row, if_pos rfl, abs_one] at h
    exact h

private theorem q_col (j : Columns I) : q I (col j) = 1 := by
  classical
  apply le_antisymm
  · rw [q_apply]
    apply ciSup_le
    intro e
    rw [coordinate_col]
    split_ifs <;> norm_num
  · have h := abs_coordinate_le_q I ⟨⊥,j.val,j.property⟩ (col j)
    have he : j = (pairIndices I ⟨⊥,j.val,j.property⟩).2 := Subtype.ext rfl
    rw [coordinate_col, if_pos he, abs_one] at h
    exact h

private theorem q_row_col (i : I) (j : Columns I) :
    q I (row i + col j) = if i < j.val then 2 else 1 := by
  classical
  have hc (e : Cell I) : coordinate I e (row i + col j) =
      (if i = e.row then 1 else 0) + (if j = (pairIndices I e).2 then 1 else 0) := by
    simp only [CoordinateSeminorm.coordinate, WithLp.add_fst, WithLp.add_snd, row, col,
      WithLp.toLp_fst, WithLp.toLp_snd, add_zero, zero_add]
    rw [unit_apply,unit_apply]
    rfl
  by_cases hij : i < j.val
  · rw [if_pos hij]
    apply le_antisymm
    · rw [q_apply]
      apply ciSup_le
      intro e
      rw [hc]
      split_ifs <;> norm_num
    · let e : Cell I := ⟨i,j.val,hij⟩
      have h := abs_coordinate_le_q I e (row i + col j)
      have he : j = (pairIndices I e).2 := Subtype.ext rfl
      rw [hc, if_pos rfl, if_pos he] at h
      norm_num at h
      exact h
  · rw [if_neg hij]
    apply le_antisymm
    · rw [q_apply]
      apply ciSup_le
      intro e
      rw [hc]
      split_ifs with hi hj hj <;> try norm_num
      exact (hij (hi.symm ▸ ((congrArg Subtype.val hj) ▸ e.row_lt_col))).elim
    · obtain ⟨j',hj'⟩ := exists_gt i
      have h := abs_coordinate_le_q I ⟨i,j',hj'⟩ (row i + col j)
      rw [hc, if_pos rfl] at h
      split_ifs at h <;> norm_num at h ⊢ <;> linarith

private def rowVec (i : I) : BanachSum I K := ⟨WithLp.toLp 2 (row i,0)⟩
private def colVec (j : Columns I) : BanachSum I K := ⟨WithLp.toLp 2 (col j,0)⟩

private theorem norm_rowVec (i : I) : ‖rowVec (K := K) i‖ = Real.sqrt 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [OmittedColumn.norm_sq, Real.sq_sqrt (by norm_num)]
  change ‖WithLp.toLp 2 (row i, (0 : K))‖ ^ 2 + q I (row i) ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, q_row]
  change ‖row (J := Columns I) i‖ ^ 2 + ‖(0 : K)‖ ^ 2 + 1 ^ 2 = _
  rw [show ‖row (J := Columns I) i‖ = 1 from (coordinates_orthonormal I (Columns I)).norm_eq_one (.inl i)]
  norm_num

private theorem norm_colVec (j : Columns I) : ‖colVec (K := K) j‖ = Real.sqrt 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [OmittedColumn.norm_sq, Real.sq_sqrt (by norm_num)]
  change ‖WithLp.toLp 2 (col j, (0 : K))‖ ^ 2 + q I (col j) ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, q_col]
  change ‖col (I := I) j‖ ^ 2 + ‖(0 : K)‖ ^ 2 + 1 ^ 2 = _
  rw [show ‖col (I := I) j‖ = 1 from (coordinates_orthonormal I (Columns I)).norm_eq_one (.inr j)]
  norm_num

def rowBall (i : I) : Ball (BanachSum I K) :=
  ⟨(Real.sqrt 2)⁻¹ • rowVec i, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_rowVec,
      inv_mul_cancel₀ (by positivity)]
    norm_num⟩

def colBall (j : Columns I) : Ball (BanachSum I K) :=
  ⟨(Real.sqrt 2)⁻¹ • colVec j, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_colVec,
      inv_mul_cancel₀ (by positivity)]
    norm_num⟩

theorem test_norm (i : I) (j : Columns I) :
    rawProfile (rowBall (K := K) i) (colBall j) =
      if i < j.val then Real.sqrt 3 else Real.sqrt (3 / 2) := by
  unfold rawProfile
  change ‖(Real.sqrt 2)⁻¹ • colVec j + (Real.sqrt 2)⁻¹ • rowVec (K := K) i‖ = _
  rw [← smul_add, add_comm (colVec j) (rowVec i), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : ‖rowVec (K := K) i + colVec j‖ ^ 2 =
      2 + (if i < j.val then 2 else 1) ^ 2 := by
    rw [OmittedColumn.norm_sq]
    change ‖WithLp.toLp 2 (row i + col j, (0 : K) + 0)‖ ^ 2 + q I (row i + col j) ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, q_row_col]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, add_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    congr 1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.add_fst, WithLp.add_snd, row, col, WithLp.toLp_fst, WithLp.toLp_snd,
      add_zero, zero_add, (unit_orthonormal I).norm_eq_one,
      (unit_orthonormal (Columns I)).norm_eq_one]
    norm_num
  split_ifs with hij
  all_goals
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    simp only [hij, if_true, if_false] at h
    rw [h]
    norm_num

variable (e : ℚ ↪o I)

private def testCol (r : ℚ) : Columns I :=
  ⟨e r,bot_lt_of_lt (e.strictMono (show r-1 < r by linarith))⟩

private theorem exists_cut_type (t : ℝ) :
    ∃ p : Types (BanachSum I K),
      (∀ r : ℚ, t < (r : ℝ) → p.val (colBall (testCol e r)) = Real.sqrt 3) ∧
      ∀ r : ℚ, (r : ℝ) < t → p.val (colBall (testCol e r)) = Real.sqrt (3/2) := by
  have hr (n : ℕ) : ∃ q : ℚ, t - 1 / ((n : ℝ)+1) < (q : ℝ) ∧ (q : ℝ) < t :=
    exists_rat_btwn (sub_lt_self _ (by positivity))
  choose q hq using hr
  let y (n : ℕ) := rowBall (K := K) (e (q n))
  let G (n : ℕ) (x : Ball (BanachSum I K)) : Set.Icc (0 : ℝ) 2 :=
    ⟨rawProfile (y n) x, norm_nonneg _, (norm_add_le _ _).trans (by
      have hx := x.property
      have hy := (y n).property
      norm_num at hx hy
      linarith)⟩
  letI : CompactSpace (Set.Icc (0 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  obtain ⟨v,_,hv⟩ := isCompact_univ.ultrafilter_le_nhds (U.map G) (by simp)
  have hg : Tendsto G (U : Filter ℕ) (𝓝 v) := hv
  let p (x : Ball (BanachSum I K)) := (v x).val
  have hp : Tendsto (fun n => rawProfile (y n)) (U : Filter ℕ) (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro x
    exact continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hg x)
  have hm : p ∈ pointwiseTypes (BanachSum I K) :=
    mem_closure_of_tendsto hp (.of_forall fun n => ⟨y n,rfl⟩)
  obtain ⟨p',hp'⟩ := exists_boundedProfile hm
  refine ⟨p',fun r hr => ?_,fun r hr => ?_⟩
  · rw [show p'.val (colBall (testCol e r)) = p (colBall (testCol e r)) from congrFun hp' _]
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hp _)
    apply tendsto_const_nhds.congr'
    apply Filter.Eventually.of_forall
    intro n
    change Real.sqrt 3 = rawProfile (rowBall (e (q n))) (colBall (testCol e r))
    have hi : e (q n) < (testCol e r).val := e.strictMono (Rat.cast_lt.mp ((hq n).2.trans hr))
    rw [test_norm, if_pos hi]
  · rw [show p'.val (colBall (testCol e r)) = p (colBall (testCol e r)) from congrFun hp' _]
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hp _)
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < t - r :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (sub_pos.mpr hr)
    filter_upwards [hU he] with n hn
    change Real.sqrt (3/2) = rawProfile (rowBall (e (q n))) (colBall (testCol e r))
    have hltR : (r : ℝ) < (q n : ℝ) := by linarith [(hq n).1]
    have hlt : r < q n := Rat.cast_lt.mp hltR
    have hi : ¬ e (q n) < (testCol e r).val := not_lt_of_ge (e.strictMono hlt).le
    rw [test_norm, if_neg hi]

def cutType (t : ℝ) : Types (BanachSum I K) := Classical.choose (exists_cut_type (K := K) e t)

theorem cutType_separated {t u : ℝ} (h : t < u) :
    Real.sqrt 3 - Real.sqrt (3/2) ≤ dist (cutType (K := K) e t) (cutType e u) := by
  obtain ⟨r,htr,hru⟩ := exists_rat_btwn h
  let x := colBall (K := K) (testCol e r)
  have ht := (Classical.choose_spec (exists_cut_type (K := K) e t)).1 r htr
  have hu := (Classical.choose_spec (exists_cut_type (K := K) e u)).2 r hru
  have hd := BoundedContinuousFunction.dist_coe_le_dist (f := (cutType (K := K) e t).val)
    (g := (cutType (K := K) e u).val) x
  change dist ((cutType (K := K) e t).val x) ((cutType (K := K) e u).val x) ≤ _ at hd
  rw [show (cutType (K := K) e t).val x = _ from ht, show (cutType (K := K) e u).val x = _ from hu,
    Real.dist_eq] at hd
  exact (le_abs_self _).trans hd

theorem separation_pos : 0 < Real.sqrt 3 - Real.sqrt (3/2) := by
  exact sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

theorem cutType_injective : Function.Injective (cutType (K := K) e) := by
  intro t u h
  rcases lt_trichotomy t u with htu | he | hut
  · have hh := cutType_separated (K := K) e htu
    rw [h,dist_self] at hh
    exact (separation_pos.not_ge hh).elim
  · exact he
  · have hh := cutType_separated (K := K) e hut
    rw [h,dist_self] at hh
    exact (separation_pos.not_ge hh).elim

end
end YTheoryNIP.NormTypeSeparation
