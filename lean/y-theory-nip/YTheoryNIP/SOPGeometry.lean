import NormFormula.Examples.HalfGraph

/-! The concrete column calculation for the strict order property. -/

namespace YTheoryNIP.StrictOrderProperty

open NormFormula NormFormula.HalfGraph
open scoped RealInnerProductSpace

noncomputable section

private theorem range_nonempty {j : ℕ} (hj : 0 < j) : (Finset.range j).Nonempty :=
  ⟨0, Finset.mem_range.mpr hj⟩

/-- The maximum and minimum of the row coefficients strictly before column j. -/
def rowMax (z : HilbertSpace) (j : ℕ) (hj : 0 < j) : ℝ :=
  (Finset.range j).sup' (range_nonempty hj) (fun k => z.fst k)

def rowMin (z : HilbertSpace) (j : ℕ) (hj : 0 < j) : ℝ :=
  (Finset.range j).inf' (range_nonempty hj) (fun k => z.fst k)

theorem rowMax_mono (z : HilbertSpace) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (h : j ≤ k) :
    rowMax z j hj ≤ rowMax z k hk := by
  apply Finset.sup'_le
  intro i hi
  exact Finset.le_sup' _ (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h))

theorem rowMin_antitone (z : HilbertSpace) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (h : j ≤ k) :
    rowMin z k hk ≤ rowMin z j hj := by
  apply Finset.le_inf'
  intro i hi
  exact Finset.inf'_le _ (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h))

private theorem add_col_coord (z : HilbertSpace) (t : ℝ) (j k l : ℕ) :
    (z + t • yVector j).fst k + (z + t • yVector j).snd l =
      z.fst k + z.snd l + (if j = l then t else 0) := by
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd,
    yVector_fst, yVector_snd, smul_zero, add_zero, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVector_apply]
  split_ifs <;> ring

private theorem pair_bound (z : HilbertSpace) (hz : qSeminorm z ≤ 2) {k l : ℕ} (h : k < l) :
    |z.fst k + z.snd l| ≤ 2 :=
  (pairSeminorm_le_qSeminorm ⟨(k,l),h⟩ z).trans hz

private theorem q_of_column (z : HilbertSpace) (t : ℝ) (j : ℕ) (hz : qSeminorm z ≤ 2)
    (b : ℝ) (hb : 2 ≤ b)
    (hu : ∀ k < j, |z.fst k + z.snd j + t| ≤ b)
    (hl : ∃ k < j, |z.fst k + z.snd j + t| = b) :
    qSeminorm (z + t • yVector j) = b := by
  apply le_antisymm
  · rw [qSeminorm_apply]
    apply ciSup_le
    rintro ⟨⟨k,l⟩,hp⟩
    rw [add_col_coord]
    by_cases he : j = l
    · subst l
      rw [if_pos rfl]
      exact hu k hp
    · rw [if_neg he, add_zero]
      exact (pair_bound z hz hp).trans hb
  · obtain ⟨k,hk,he⟩ := hl
    have h := pairSeminorm_le_qSeminorm ⟨(k,j),hk⟩ (z + t • yVector j)
    change |(z + t • yVector j).fst k + (z + t • yVector j).snd j| ≤ _ at h
    rw [add_col_coord, if_pos rfl, he] at h
    exact h

/-- For t > 4 the perturbed column dominates every unperturbed column. -/
theorem q_add_column (z : HilbertSpace) (hz : qSeminorm z ≤ 2) {j : ℕ} (hj : 0 < j)
    {t : ℝ} (ht : 4 < t) :
    qSeminorm (z + t • yVector j) = t + z.snd j + rowMax z j hj := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_mem_eq_sup' (range_nonempty hj) (fun k => z.fst k)
  have hk' := Finset.mem_range.mp hk
  have hm' : rowMax z j hj = z.fst k := hm
  have hsign (l : ℕ) (hl : l < j) : 0 ≤ z.fst l + z.snd j + t := by
    linarith [(abs_le.mp (pair_bound z hz hl)).1]
  apply q_of_column z t j hz
  · rw [hm']
    linarith [(abs_le.mp (pair_bound z hz hk')).1]
  · intro l hl
    rw [abs_of_nonneg (hsign l hl)]
    have h : z.fst l ≤ rowMax z j hj :=
      Finset.le_sup' _ (Finset.mem_range.mpr hl)
    linarith
  · exact ⟨k,hk',by rw [abs_of_nonneg (hsign k hk'), hm']; ring⟩

theorem q_sub_column (z : HilbertSpace) (hz : qSeminorm z ≤ 2) {j : ℕ} (hj : 0 < j)
    {t : ℝ} (ht : 4 < t) :
    qSeminorm (z - t • yVector j) = t - z.snd j - rowMin z j hj := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_mem_eq_inf' (range_nonempty hj) (fun k => z.fst k)
  have hk' := Finset.mem_range.mp hk
  have hm' : rowMin z j hj = z.fst k := hm
  have hsign (l : ℕ) (hl : l < j) : z.fst l + z.snd j + -t ≤ 0 := by
    linarith [(abs_le.mp (pair_bound z hz hl)).2]
  rw [sub_eq_add_neg, ← neg_smul]
  apply q_of_column z (-t) j hz
  · rw [hm']
    linarith [(abs_le.mp (pair_bound z hz hk')).2]
  · intro l hl
    rw [abs_of_nonpos (hsign l hl)]
    have h : rowMin z j hj ≤ z.fst l :=
      Finset.inf'_le _ (Finset.mem_range.mpr hl)
    linarith
  · exact ⟨k,hk',by rw [abs_of_nonpos (hsign k hk'), hm']; ring⟩

theorem norm_yVector (j : ℕ) : ‖yVector j‖ = 1 := by
  have h : ‖yVector j‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, yVector_fst, yVector_snd, basisVector_norm, norm_zero]
    norm_num
  nlinarith [norm_nonneg (yVector j)]

theorem q_yVector {j : ℕ} (hj : 0 < j) : qSeminorm (yVector j) = 1 := by
  have h (k l : ℕ) : |(yVector j).fst k + (yVector j).snd l| = if j = l then 1 else 0 := by
    rw [yVector_fst, yVector_snd, basisVector_apply, show (0 : RealL2) k = 0 from rfl, zero_add]
    split_ifs <;> norm_num
  apply le_antisymm
  · rw [qSeminorm_apply]
    apply ciSup_le
    intro p
    rw [h]
    split_ifs <;> norm_num
  · have hp := pairSeminorm_le_qSeminorm ⟨(0,j),hj⟩ (yVector j)
    change |(yVector j).fst 0 + (yVector j).snd j| ≤ _ at hp
    simpa only [h, if_pos rfl] using hp

private theorem norm_sq_Y (x : Y) : ‖x‖ ^ 2 = ‖x.toHilbert‖ ^ 2 + qSeminorm x.toHilbert ^ 2 :=
  augmentedNorm_sq _ _

def G (t : ℝ) (x y : Y) : ℝ := ‖x + t • y‖ ^ 2 + ‖x - t • y‖ ^ 2

theorem G_column (x : Y) (hx : ‖x‖ ≤ 2) {j : ℕ} (hj : 0 < j) {t : ℝ} (ht : 4 < t) :
    G t x (yInY j) = 2 * ‖x.toHilbert‖ ^ 2 + 4 * t ^ 2 +
      2 * t * (rowMax x.toHilbert j hj - rowMin x.toHilbert j hj) +
      (x.toHilbert.snd j + rowMax x.toHilbert j hj) ^ 2 +
      (x.toHilbert.snd j + rowMin x.toHilbert j hj) ^ 2 := by
  have hq := (qSeminorm_le_yNorm x.toHilbert).trans hx
  rw [G, norm_sq_Y, norm_sq_Y]
  change (‖x.toHilbert + t • yVector j‖ ^ 2 + qSeminorm (x.toHilbert + t • yVector j) ^ 2) +
    (‖x.toHilbert - t • yVector j‖ ^ 2 + qSeminorm (x.toHilbert - t • yVector j) ^ 2) = _
  rw [q_add_column _ hq hj ht, q_sub_column _ hq hj ht,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_yVector, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  ring

theorem column_difference (x : Y) (hx : ‖x‖ ≤ 2) {j : ℕ} (hj : 0 < j) :
    G 6 x (yInY j) - G 5 x (yInY j) =
      44 + 2 * (rowMax x.toHilbert j hj - rowMin x.toHilbert j hj) := by
  rw [G_column x hx hj (by norm_num : (4 : ℝ) < 6),
    G_column x hx hj (by norm_num : (4 : ℝ) < 5)]
  ring

theorem row_spread_xVector {i j : ℕ} (hj : 1 < j) :
    rowMax (xVector i) j (by omega) - rowMin (xVector i) j (by omega) =
      if i < j then 1 else 0 := by
  have h (k : ℕ) : (xVector i).fst k = if i = k then 1 else 0 := by
    rw [xVector_fst, basisVector_apply]
  have hm : rowMin (xVector i) j (by omega) = 0 := by
    apply le_antisymm
    · let k := if i = 0 then 1 else 0
      have hk : k < j := by dsimp [k]; split_ifs <;> omega
      have he : i ≠ k := by dsimp [k]; split_ifs <;> omega
      exact (Finset.inf'_le _ (Finset.mem_range.mpr hk)).trans_eq (by rw [h, if_neg he])
    · apply Finset.le_inf'
      intro k _
      rw [h]
      split_ifs <;> norm_num
  rw [hm, sub_zero]
  split_ifs with hi
  · apply le_antisymm
    · apply Finset.sup'_le
      intro k _
      rw [h]
      split_ifs <;> norm_num
    · exact (show (xVector i).fst i = 1 by rw [h, if_pos rfl]).ge.trans
        (Finset.le_sup' _ (Finset.mem_range.mpr hi))
  · apply le_antisymm
    · apply Finset.sup'_le
      intro k hk
      rw [h, if_neg (by have := Finset.mem_range.mp hk; omega)]
    · exact (show (xVector i).fst 0 = 0 by rw [h, if_neg (by omega)]).ge.trans
        (Finset.le_sup' _ (Finset.mem_range.mpr (by omega)))

end
end YTheoryNIP.StrictOrderProperty
