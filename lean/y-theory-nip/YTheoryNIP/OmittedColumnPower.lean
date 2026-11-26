import YTheoryNIP.OmittedColumn
import YTheoryNIP.UltrapowerMaps

/-! The coordinate span and seminorm in the Hilbert ultrapower of the omitted-column model. -/

namespace YTheoryNIP.OmittedColumnPower

open HilbertCoordinates UltrapowerMaps NormFormula NormFormula.BanachUltrapower
open Filter StepOne
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

variable {Ω I : Type*} (U : Ultrafilter Ω) [LinearOrder I] [OrderBot I] [NoMaxOrder I]

abbrev GermOf (T : Type*) := Germ (U : Filter Ω) T
abbrev Power := BanachUltrapower U (OmittedColumn.Space I)

instance (priority := low) germLinearOrder : LinearOrder (GermOf U I) where
  __ := (inferInstance : PartialOrder (GermOf U I))
  le_total a b := Germ.inductionOn₂ a b fun i j =>
    U.eventually_or.mp (.of_forall (fun w => le_total (i w) (j w)))
  toDecidableLE := Classical.decRel _
  min := fun a b => @ite _ (a ≤ b) (Classical.propDecidable _) a b
  max := fun a b => @ite _ (a ≤ b) (Classical.propDecidable _) b a

omit [OrderBot I] [NoMaxOrder I] in
theorem germ_lt_iff (i j : Ω → I) :
    (i : GermOf U I) < (j : GermOf U I) ↔ ∀ᶠ w in U, i w < j w := by
  rw [lt_iff_not_ge, Germ.coe_le]
  change (¬ (∀ᶠ w in (U : Filter Ω), j w ≤ i w)) ↔ _
  rw [← U.eventually_not]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ => lt_iff_not_ge.symm)

/-- The indexed vectors associated to any bounded family of unit coordinate vectors. -/
def germVector {T H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : T → H) (hv : ∀ i, ‖v i‖ ≤ 1) (a : GermOf U T) : BanachUltrapower U H :=
  Quotient.liftOn a (fun i => ofBounded U (boundedFamily (v ∘ i) 1 (fun w => hv (i w))))
    (fun i j h => ofBounded_eq_of_eventuallyEq U
      ((show ∀ᶠ w in U, i w = j w from h).mono fun _ hw => congrArg v hw))

theorem germVector_rep {T H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : T → H) (hv : ∀ i, ‖v i‖ ≤ 1) (i : Ω → T) :
    germVector U v hv (i : GermOf U T) =
      ofBounded U (boundedFamily (v ∘ i) 1 (fun w => hv (i w))) := rfl

omit [NoMaxOrder I] in
private theorem row_le (i : I) : ‖(row i : OmittedColumn.Space I)‖ ≤ 1 :=
  ((coordinates_orthonormal I (OmittedColumn.Columns I)).norm_eq_one (.inl i)).le

omit [NoMaxOrder I] in
private theorem col_le (j : OmittedColumn.Columns I) : ‖(col j : OmittedColumn.Space I)‖ ≤ 1 :=
  ((coordinates_orthonormal I (OmittedColumn.Columns I)).norm_eq_one (.inr j)).le

abbrev indexedRow := germVector U (row : I → OmittedColumn.Space I) row_le
abbrev indexedCol := germVector U (col : OmittedColumn.Columns I → OmittedColumn.Space I) col_le

/-- Index germs of admissible columns are exactly the indices above the least point. -/
theorem column_indices :
    Set.range (Germ.map (Subtype.val : OmittedColumn.Columns I → I) :
      GermOf U (OmittedColumn.Columns I) → GermOf U I) = Set.Ioi ⊥ := by
  ext a
  induction a using Germ.inductionOn with
  | _ j =>
    constructor
    · rintro ⟨b, hb⟩
      induction b using Germ.inductionOn with
      | _ k =>
        change ((fun w => (k w).val) : GermOf U I) = (j : GermOf U I) at hb
        apply (germ_lt_iff U (fun _ => (⊥ : I)) j).mpr
        filter_upwards [Germ.coe_eq.mp hb] with w hw
        rw [← hw]
        exact (k w).property
    · intro hj
      classical
      obtain ⟨b, hb⟩ := exists_gt (⊥ : I)
      let k (w : Ω) : OmittedColumn.Columns I :=
        if h : ⊥ < j w then ⟨j w, h⟩ else ⟨b, hb⟩
      refine ⟨(k : GermOf U _), ?_⟩
      change ((fun w => (k w).val) : GermOf U I) = (j : GermOf U I)
      apply Germ.coe_eq.mpr
      filter_upwards [(germ_lt_iff U (fun _ => (⊥ : I)) j).mp hj] with w hw
      exact congrArg Subtype.val (dif_pos hw : k w = ⟨j w, hw⟩)

def indexedFamily : GermOf U I ⊕ GermOf U (OmittedColumn.Columns I) → Power (I := I) U :=
  Sum.elim (indexedRow (I := I) U) (indexedCol (I := I) U)

def A : Submodule ℝ (Power (I := I) U) :=
  (Submodule.span ℝ (Set.range (indexedFamily (I := I) U))).topologicalClosure

abbrev D := (A (I := I) U)ᗮ

omit [NoMaxOrder I] in
theorem isClosed_A : IsClosed (A (I := I) U : Set (Power (I := I) U)) :=
  Submodule.isClosed_topologicalClosure _

omit [NoMaxOrder I] in
theorem indexed_mem_A (i : GermOf U I ⊕ GermOf U (OmittedColumn.Columns I)) :
    indexedFamily U i ∈ A U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

omit [NoMaxOrder I] in
theorem mem_D_iff (x : Power (I := I) U) :
    x ∈ D U ↔ ∀ i, ⟪x, indexedFamily U i⟫ = 0 := by
  constructor
  · exact fun h i => ((A U).mem_orthogonal' x).mp h _ (indexed_mem_A U i)
  · intro h
    change x ∈ (Submodule.span ℝ (Set.range (indexedFamily (I := I) U))).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    have hs : Submodule.span ℝ (Set.range (indexedFamily (I := I) U)) ≤
        (innerSL ℝ x).toLinearMap.ker := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact h i)
    exact fun _ hy => LinearMap.mem_ker.mp (hs hy)

theorem diagonal_eq_germVector {T H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : T → H) (hv : ∀ i, ‖v i‖ ≤ 1) (i : T) :
    diagonal U (v i) = germVector U v hv (((fun _ : Ω => i) : Ω → T) : GermOf U T) :=
  ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

omit [NoMaxOrder I] in
theorem diagonal_mem_A (x : OmittedColumn.Space I) :
    diagonal U x ∈ A U := by
  let L := diagonalIsometry (E := OmittedColumn.Space I) U
  let W := Submodule.span ℝ
    (Set.range (Sum.elim (row : I → OmittedColumn.Space I) col))
  have h : W ≤ (A U).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i | j, rfl⟩
    · change diagonal U (row (J := OmittedColumn.Columns I) i) ∈ A U
      rw [diagonal_eq_germVector U _ row_le]
      exact indexed_mem_A U (.inl (((fun _ : Ω => i) : Ω → I) : GermOf U I))
    · change diagonal U (col (I := I) j) ∈ A U
      rw [diagonal_eq_germVector U _ col_le]
      exact indexed_mem_A U (.inr (((fun _ : Ω => j) : Ω → OmittedColumn.Columns I) : GermOf U (OmittedColumn.Columns I)))
  have hc : W.topologicalClosure ≤ (A U).comap L.toLinearMap :=
    Submodule.topologicalClosure_minimal W h ((isClosed_A (I := I) U).preimage L.continuous)
  have hw : W.topologicalClosure = ⊤ := span_coordinates I _
  rw [hw] at hc
  exact hc Submodule.mem_top

/-- The two index germs of an admissible pair family. -/
def pairRow : GermOf U (CellGraph.Cell I) → GermOf U I := Germ.map CellGraph.Cell.row
def pairColumn : GermOf U (CellGraph.Cell I) → GermOf U (OmittedColumn.Columns I) :=
  Germ.map fun p => ⟨p.col, bot_lt_of_lt p.row_lt_col⟩

def powerCoordinate (x : Power (I := I) U) (p : GermOf U (CellGraph.Cell I)) : ℝ :=
  ⟪x, indexedRow U (pairRow U p)⟫ + ⟪x, indexedCol U (pairColumn U p)⟫

noncomputable def qPower (x : Power (I := I) U) : ℝ := ⨆ p, |powerCoordinate U x p|

omit [NoMaxOrder I] in
theorem qPower_add_D (x y : Power (I := I) U) (hy : y ∈ D U) :
    qPower U (x + y) = qPower U x := by
  unfold qPower
  congr 1
  funext p
  have hr := (mem_D_iff U y).mp hy (.inl (pairRow U p))
  have hc := (mem_D_iff U y).mp hy (.inr (pairColumn U p))
  change ⟪y, indexedRow U (pairRow U p)⟫ = 0 at hr
  change ⟪y, indexedCol U (pairColumn U p)⟫ = 0 at hc
  simp [powerCoordinate, inner_add_left, hr, hc]

omit [NoMaxOrder I] in
/-- The seminorm agrees with its value at the orthogonal projection onto the coordinate span. -/
theorem qPower_projection (x : Power (I := I) U) :
    letI : CompleteSpace (A (I := I) U) := (isClosed_A (I := I) U).completeSpace_coe
    qPower U x = qPower U ((A (I := I) U).starProjection x) := by
  let W := A (I := I) U
  letI : CompleteSpace W := (isClosed_A (I := I) U).completeSpace_coe
  change qPower U x = qPower U (W.starProjection x)
  have h := qPower_add_D U (W.starProjection x) (x - W.starProjection x)
    (W.sub_starProjection_mem_orthogonal x)
  simpa [add_comm (W.starProjection x)] using h

/-- Every ordered cell of the index ultrapower has a representative family of ordered cells. -/
theorem pair_indices (i j : GermOf U I) :
    i < j ↔ ∃ p : GermOf U (CellGraph.Cell I), pairRow U p = i ∧
      Germ.map (Subtype.val : OmittedColumn.Columns I → I) (pairColumn U p) = j := by
  classical
  constructor
  · induction i, j using Germ.inductionOn₂ with
    | _ i j =>
      intro h
      obtain ⟨b, hb⟩ := exists_gt (⊥ : I)
      let p (w : Ω) : CellGraph.Cell I :=
        if h : i w < j w then ⟨i w, j w, h⟩ else ⟨⊥, b, hb⟩
      have he := (germ_lt_iff U i j).mp h
      refine ⟨(p : GermOf U _), ?_, ?_⟩
      · change ((fun w => (p w).row) : GermOf U I) = (i : GermOf U I)
        apply Germ.coe_eq.mpr
        filter_upwards [he] with w hw
        exact congrArg CellGraph.Cell.row (dif_pos hw : p w = ⟨i w, j w, hw⟩)
      · change ((fun w => (p w).col) : GermOf U I) = (j : GermOf U I)
        apply Germ.coe_eq.mpr
        filter_upwards [he] with w hw
        exact congrArg CellGraph.Cell.col (dif_pos hw : p w = ⟨i w, j w, hw⟩)
  · rintro ⟨p, rfl, rfl⟩
    induction p using Germ.inductionOn with
    | _ p =>
      exact (germ_lt_iff U (fun w => (p w).row) (fun w => (p w).col)).mpr
        (.of_forall fun w => (p w).row_lt_col)

omit [NoMaxOrder I] in
theorem powerCoordinate_rep (x : Power (I := I) U) (p : Ω → CellGraph.Cell I) :
    powerCoordinate U x (p : GermOf U (CellGraph.Cell I)) =
      ⟪x, ofBounded U (boundedFamily
        (fun w => (row (p w).row : OmittedColumn.Space I)) 1 (fun w => row_le (p w).row))⟫ +
      ⟪x, ofBounded U (boundedFamily
        (fun w => (col ⟨(p w).col, bot_lt_of_lt (p w).row_lt_col⟩ : OmittedColumn.Space I))
        1 (fun w => col_le ⟨(p w).col, bot_lt_of_lt (p w).row_lt_col⟩))⟫ := rfl

omit [NoMaxOrder I] in
theorem tendsto_coordinate (x : lp (fun _ : Ω => OmittedColumn.Space I) ∞)
    (p : Ω → CellGraph.Cell I) :
    Tendsto (fun w => |OmittedColumn.coordinate I (p w) (x w)|) U
      (𝓝 |powerCoordinate U (ofBounded U x) (p : GermOf U (CellGraph.Cell I))|) := by
  rw [powerCoordinate_rep]
  let r : Ω → OmittedColumn.Space I := fun w => row (p w).row
  let c : Ω → OmittedColumn.Space I := fun w => col ⟨(p w).col, bot_lt_of_lt (p w).row_lt_col⟩
  let a := boundedFamily r 1 (fun w => row_le (p w).row)
  let b := boundedFamily c 1 (fun w => col_le ⟨(p w).col, bot_lt_of_lt (p w).row_lt_col⟩)
  have h := ((tendsto_inner_ofBounded U x a).add (tendsto_inner_ofBounded U x b)).abs
  apply h.congr
  intro w
  change |⟪x w, row (p w).row⟫ + ⟪x w, col ⟨(p w).col, bot_lt_of_lt (p w).row_lt_col⟩⟫| =
    |OmittedColumn.coordinate I (p w) (x w)|
  rw [inner_row, inner_col]
  rfl

private def qFamily (x : lp (fun _ : Ω => OmittedColumn.Space I) ∞) : lp (fun _ : Ω => ℝ) ∞ :=
  boundedFamily (fun w => OmittedColumn.q I (x w)) (2 * ‖x‖) fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
    exact (OmittedColumn.q_le I (x w)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x w) (by norm_num))

omit [NoMaxOrder I] in
private theorem indexedRow_norm (i : GermOf U I) : ‖indexedRow U i‖ = 1 := by
  induction i using Germ.inductionOn with
  | _ i =>
    rw [show indexedRow U (i : GermOf U I) = _ from germVector_rep U _ row_le i]
    apply norm_ofBounded_eq U
    exact .of_forall fun w => (coordinates_orthonormal I (OmittedColumn.Columns I)).norm_eq_one (.inl (i w))

omit [NoMaxOrder I] in
private theorem indexedCol_norm (i : GermOf U (OmittedColumn.Columns I)) :
    ‖indexedCol U i‖ = 1 := by
  induction i using Germ.inductionOn with
  | _ i =>
    rw [show indexedCol U (i : GermOf U (OmittedColumn.Columns I)) = _ from germVector_rep U _ col_le i]
    apply norm_ofBounded_eq U
    exact .of_forall fun w => (coordinates_orthonormal I (OmittedColumn.Columns I)).norm_eq_one (.inr (i w))

omit [NoMaxOrder I] in
private theorem powerCoordinate_bound (x : Power (I := I) U) (p : GermOf U (CellGraph.Cell I)) :
    |powerCoordinate U x p| ≤ 2 * ‖x‖ := by
  have hr := abs_real_inner_le_norm x (indexedRow U (pairRow U p))
  have hc := abs_real_inner_le_norm x (indexedCol U (pairColumn U p))
  rw [indexedRow_norm, mul_one] at hr
  rw [indexedCol_norm, mul_one] at hc
  exact (abs_add_le _ _).trans (by linarith)

omit [NoMaxOrder I] in
theorem bddAbove_powerCoordinate (x : Power (I := I) U) :
    BddAbove (Set.range fun p => |powerCoordinate U x p|) :=
  ⟨_, Set.forall_mem_range.mpr (powerCoordinate_bound U x)⟩

private instance cellGermNonempty : Nonempty (GermOf U (CellGraph.Cell I)) := by
  obtain ⟨j, hj⟩ := exists_gt (⊥ : I)
  let p : CellGraph.Cell I := ⟨⊥, j, hj⟩
  exact ⟨(((fun _ : Ω => p) : Ω → CellGraph.Cell I) : GermOf U (CellGraph.Cell I))⟩

set_option maxHeartbeats 800000 in
/-- The omitted-column form of the coordinate-supremum identity on bounded representatives. -/
theorem tendsto_qPower (x : lp (fun _ : Ω => OmittedColumn.Space I) ∞) :
    Tendsto (fun w => OmittedColumn.q I (x w)) U (𝓝 (qPower U (ofBounded U x))) := by
  let l := ‖ofBounded U (qFamily x)‖
  have hl : Tendsto (fun w => OmittedColumn.q I (x w)) U (𝓝 l) := by
    simpa only [qFamily, boundedFamily_apply, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
      using tendsto_norm_ofBounded U (qFamily x)
  have he : qPower U (ofBounded U x) = l := by
    apply le_antisymm
    · apply ciSup_le
      intro p
      induction p using Germ.inductionOn with
      | _ p =>
        exact le_of_tendsto_of_tendsto (tendsto_coordinate U x p) hl
          (.of_forall fun w => OmittedColumn.abs_coordinate_le_q I (p w) (x w))
    · by_contra! hc
      let r := (qPower U (ofBounded U x) + l) / 2
      have hr : r < l := by dsimp [r]; linarith
      obtain ⟨j, hj⟩ := exists_gt (⊥ : I)
      letI : Nonempty (CellGraph.Cell I) := ⟨⟨⊥, j, hj⟩⟩
      have hp (w : Ω) (hw : r < OmittedColumn.q I (x w)) :
          ∃ p : CellGraph.Cell I, r < |OmittedColumn.coordinate I p (x w)| := by
        rw [OmittedColumn.q_apply] at hw
        exact exists_lt_of_lt_ciSup hw
      let p (w : Ω) : CellGraph.Cell I :=
        if hw : r < OmittedColumn.q I (x w) then Classical.choose (hp w hw) else ⟨⊥,j,hj⟩
      have hle : r ≤ |powerCoordinate U (ofBounded U x) (p : GermOf U _)| := by
        apply ge_of_tendsto (tendsto_coordinate U x p)
        filter_upwards [hl.eventually_const_lt hr] with w hw
        have hs := (Classical.choose_spec (hp w hw)).le
        simpa only [p, dif_pos hw] using hs
      have hs : |powerCoordinate U (ofBounded U x) (p : GermOf U (CellGraph.Cell I))| ≤
          qPower U (ofBounded U x) := by
        unfold qPower
        exact le_ciSup (f := fun p : GermOf U (CellGraph.Cell I) =>
          |powerCoordinate U (ofBounded U x) p|)
          (bddAbove_powerCoordinate U (ofBounded U x)) (p : GermOf U (CellGraph.Cell I))
      have hh := hle.trans hs
      dsimp [r] at hh
      linarith
  rw [he]
  exact hl

theorem qPower_continuous : Continuous (qPower (I := I) U) := by
  have h (x y : Power (I := I) U) : qPower U x ≤ qPower U y + 2 * ‖x - y‖ := by
    apply ciSup_le
    intro p
    have he : powerCoordinate U x p =
        powerCoordinate U y p + powerCoordinate U (x - y) p := by
      simp only [powerCoordinate, inner_sub_left]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add
      (le_ciSup (bddAbove_powerCoordinate U y) p) (powerCoordinate_bound U (x - y) p))
  apply (show LipschitzWith 2 (qPower (I := I) U) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have hy := h y x
  rw [norm_sub_rev y x] at hy
  change |qPower U x - qPower U y| ≤ 2 * ‖x - y‖
  exact abs_le.mpr ⟨by linarith, by linarith [h x y]⟩


end
end YTheoryNIP.OmittedColumnPower
