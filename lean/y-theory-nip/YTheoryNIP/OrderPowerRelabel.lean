import YTheoryNIP.CoordinatePowerRelabel
import YTheoryNIP.StepThree

/-! Order-preserving relabeling of the Banach ultrapowers. -/

namespace YTheoryNIP.OrderPowerRelabel

open NormFormula NormFormula.BanachUltrapower Filter
open ContinuousLogic IntrinsicFormula
open OmittedColumnPower HilbertCoordinates UltrapowerMaps CoordinatePowerRelabel
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 850000

variable {Ω I J : Type*} (U : Ultrafilter Ω)
variable [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J]

local notation "C" => OmittedColumn.Columns
local notation "G" => GermOf U

theorem colGerm_injective {S : Type*} [LinearOrder S] [OrderBot S] :
    Function.Injective (Germ.map (Subtype.val : C S → S) : G (C S) → G S) := by
  intro a b
  induction a, b using Germ.inductionOn₂ with
  | _ i j =>
    intro h
    apply Germ.coe_eq.mpr
    exact (Germ.coe_eq.mp h).mono fun _ hw => Subtype.ext hw

/-- Column germs are precisely the points of the ultrapower strictly above its least point. -/
def columnGerms {S : Type*} [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    G (C S) ≃ C (G S) :=
  (Equiv.ofInjective _ (colGerm_injective U)).trans (Equiv.setCongr (column_indices U))

def columnsEquiv {S T : Type*} [LinearOrder S] [OrderBot S] [LinearOrder T] [OrderBot T]
    (e : S ≃ T) (he : e ⊥ = ⊥) : C S ≃ C T :=
  e.subtypeEquiv (fun s => by
    rw [bot_lt_iff_ne_bot, bot_lt_iff_ne_bot, ← he, e.injective.ne_iff])

variable [NoMaxOrder I] [NoMaxOrder J]

def relabelColumns (σ : G I ≃o G J) : G (C I) ≃ G (C J) :=
  (columnGerms U).trans ((columnsEquiv σ.toEquiv σ.map_bot).trans (columnGerms U).symm)

theorem relabelColumns_val (σ : G I ≃o G J) (b : G (C I)) :
    Germ.map (Subtype.val : C J → J) (relabelColumns U σ b) =
      σ (Germ.map (Subtype.val : C I → I) b) := by
  change (columnGerms U (relabelColumns U σ b)).val = σ (columnGerms U b).val
  unfold relabelColumns
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private def relabelAxis (σ : G I ≃o G J) : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J)) :=
  σ.toEquiv.sumCongr (relabelColumns U σ)

private theorem pairColumn_exists {S : Type*} [LinearOrder S] [OrderBot S] [NoMaxOrder S]
    (i : G S) (j : G (C S)) :
    (i < Germ.map (Subtype.val : C S → S) j) ↔
      ∃ p : G (CellGraph.Cell S), pairRow U p = i ∧ pairColumn U p = j := by
  rw [pair_indices]
  constructor
  · rintro ⟨p, hi, hj⟩
    exact ⟨p, hi, colGerm_injective U hj⟩
  · rintro ⟨p, hi, hj⟩
    exact ⟨p, hi, congrArg (Germ.map (Subtype.val : C S → S)) hj⟩

private theorem pair_maps (σ : G I ≃o G J) (p : G (CellGraph.Cell I)) :
    ∃ r : G (CellGraph.Cell J), pairRow U r = σ (pairRow U p) ∧
      pairColumn U r = relabelColumns U σ (pairColumn U p) := by
  apply (pairColumn_exists U _ _).mp
  rw [relabelColumns_val, σ.lt_iff_lt]
  exact (pairColumn_exists U _ _).mpr ⟨p, rfl, rfl⟩

private theorem pair_surj (σ : G I ≃o G J) (r : G (CellGraph.Cell J)) :
    ∃ p : G (CellGraph.Cell I), pairRow U r = σ (pairRow U p) ∧
      pairColumn U r = relabelColumns U σ (pairColumn U p) := by
  let a := σ.symm (pairRow U r)
  let b := (relabelColumns U σ).symm (pairColumn U r)
  have ha : σ a = pairRow U r := σ.apply_symm_apply _
  have hb : relabelColumns U σ b = pairColumn U r := Equiv.apply_symm_apply _ _
  have h : a < Germ.map (Subtype.val : C I → I) b := by
    apply σ.lt_iff_lt.mp
    rw [ha, ← relabelColumns_val, hb]
    exact (pairColumn_exists U _ _).mpr ⟨r, rfl, rfl⟩
  obtain ⟨p, hp, hp'⟩ := (pairColumn_exists U a b).mp h
  exact ⟨p, (hp ▸ ha).symm, (hp' ▸ hb).symm⟩

/-- Extend the order relabeling by an isometry of the invisible complements. -/
def hilbertOrderIso (σ : G I ≃o G J)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) :
    Power (I := I) U ≃ₗᵢ[ℝ] Power (I := J) U :=
  hilbertRelabel U (relabelAxis U σ) d

theorem hilbertOrderIso_row (σ : G I ≃o G J)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (a : G I) :
    hilbertOrderIso U σ d (indexedRow U a) = indexedRow U (σ a) :=
  hilbertRelabel_axis U (relabelAxis U σ) d (.inl a)

theorem hilbertOrderIso_col (σ : G I ≃o G J)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (b : G (C I)) :
    hilbertOrderIso U σ d (indexedCol U b) = indexedCol U (relabelColumns U σ b) :=
  hilbertRelabel_axis U (relabelAxis U σ) d (.inr b)

private theorem coordinate_eq (σ : G I ≃o G J)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (x : Power (I := I) U)
    (p : G (CellGraph.Cell I)) (r : G (CellGraph.Cell J))
    (h : pairRow U r = σ (pairRow U p)) (h' : pairColumn U r = relabelColumns U σ (pairColumn U p)) :
    powerCoordinate U (hilbertOrderIso U σ d x) r = powerCoordinate U x p := by
  simp only [powerCoordinate, h, h', ← hilbertOrderIso_row U σ d, ← hilbertOrderIso_col U σ d,
    LinearIsometryEquiv.inner_map_map]

private theorem cellGerms_nonempty (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    Nonempty (G (CellGraph.Cell S)) := by
  obtain ⟨j, hj⟩ := exists_gt (⊥ : S)
  exact ⟨(((fun _ : Ω => ⟨⊥, j, hj⟩) : Ω → CellGraph.Cell S) : G _)⟩

theorem hilbertOrderIso_q (σ : G I ≃o G J)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (x : Power (I := I) U) :
    qPower U (hilbertOrderIso U σ d x) = qPower U x := by
  letI := cellGerms_nonempty U I
  letI := cellGerms_nonempty U J
  unfold qPower
  apply le_antisymm
  · apply ciSup_le
    intro r
    obtain ⟨p,h,h'⟩ := pair_surj U σ r
    rw [coordinate_eq U σ d x p r h h']
    exact le_ciSup (bddAbove_powerCoordinate U x) p
  · apply ciSup_le
    intro p
    obtain ⟨r,h,h'⟩ := pair_maps U σ p
    rw [← coordinate_eq U σ d x p r h h']
    exact le_ciSup (bddAbove_powerCoordinate U (hilbertOrderIso U σ d x)) r

def basedEquiv [Countable I] [Countable J] : I ≃ J := by
  classical
  letI : Infinite I := NoMaxOrder.infinite
  letI : Infinite J := NoMaxOrder.infinite
  let e : I ≃ J :=
    (Classical.choice (inferInstance : Nonempty (ℕ ≃ I))).symm.trans (Classical.choice inferInstance)
  exact e.trans (Equiv.swap (e ⊥) ⊥)

theorem basedEquiv_bot [Countable I] [Countable J] : basedEquiv (I := I) (J := J) ⊥ = ⊥ := by
  unfold basedEquiv
  exact Equiv.swap_apply_left _ _

/-- The two pieces of the manuscript relabeling yield an isometry in the Hilbert presentation. -/
def orderRelabel [Countable I] [Countable J] (σ : G I ≃o G J) :
    Power (I := I) U ≃ₗᵢ[ℝ] Power (I := J) U :=
  hilbertOrderIso U σ (complementIso U basedEquiv (columnsEquiv basedEquiv basedEquiv_bot))

variable [Countable I] [Countable J]
variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def relabelSum (σ : G I ≃o G J) :=
  (orderRelabel U σ).withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (BanachUltrapower U K))

/-- The relabeling from Lemma 3.6 for an omitted-column space with any fixed Hilbert summand. -/
def sumPowerIso (σ : G I ≃o G J) :
    BanachUltrapower U (OmittedColumn.BanachSum I K) ≃ₗᵢ[ℝ]
      BanachUltrapower U (OmittedColumn.BanachSum J K) where
  toLinearEquiv := (AddHilbertSummand.picture (I := I) U K).trans
    ((relabelSum U K σ).toLinearEquiv.trans (AddHilbertSummand.picture (I := J) U K).symm)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let P := AddHilbertSummand.picture (I := I) U K
    let Q := AddHilbertSummand.picture (I := J) U K
    let T := relabelSum U K σ
    change ‖Q.symm (T (P x))‖ ^ 2 = ‖x‖ ^ 2
    rw [AddHilbertSummand.picture_norm_sq U (Q.symm (T (P x))), Q.apply_symm_apply,
      T.norm_map, AddHilbertSummand.picture_norm_sq U x]
    change ‖P x‖ ^ 2 + qPower U (orderRelabel U σ (P x).fst) ^ 2 =
      ‖P x‖ ^ 2 + qPower U (P x).fst ^ 2
    rw [orderRelabel, hilbertOrderIso_q]

def fullPowerIso (σ : G I ≃o G J) :
    BanachUltrapower U (StepThree.Full I) ≃ₗᵢ[ℝ] BanachUltrapower U (StepThree.Full J) :=
  (mapIsometryEquiv U (StepThree.fullIso I).symm).trans
    ((sumPowerIso U ℝ σ).trans (mapIsometryEquiv U (StepThree.fullIso J)))

private def axisClass {T H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : T → H) (R : ℝ) (hv : ∀ t, ‖v t‖ ≤ R) (a : G T) : BanachUltrapower U H :=
  Quotient.liftOn a (fun i => ofBounded U (boundedFamily (v ∘ i) R (fun w => hv (i w))))
    (fun i j h => StepOne.ofBounded_eq_of_eventuallyEq U
      ((show ∀ᶠ w in U, i w = j w from h).mono fun _ hw => congrArg v hw))

private theorem mapL_axisClass {T H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] (L : H →L[ℝ] H')
    (v : T → H) (R : ℝ) (hv : ∀ t, ‖v t‖ ≤ R) (v' : T → H') (R' : ℝ)
    (hv' : ∀ t, ‖v' t‖ ≤ R') (h : ∀ t, L (v t) = v' t) (a : G T) :
    mapL U L (axisClass U v R hv a) = axisClass U v' R' hv' a := by
  induction a using Germ.inductionOn with
  | _ i =>
    change mapL U L (ofBounded U _) = ofBounded U _
    rw [mapL, map_ofBounded]
    exact StepOne.ofBounded_eq_of_eventuallyEq U (.of_forall fun w => h (i w))

private theorem mapIsometryEquiv_axisClass {T H H' : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (L : H ≃ₗᵢ[ℝ] H') (v : T → H) (R : ℝ) (hv : ∀ t, ‖v t‖ ≤ R)
    (v' : T → H') (R' : ℝ) (hv' : ∀ t, ‖v' t‖ ≤ R') (h : ∀ t, L (v t) = v' t) (a : G T) :
    mapIsometryEquiv U L (axisClass U v R hv a) = axisClass U v' R' hv' a := by
  induction a using Germ.inductionOn with
  | _ i =>
    change mapIsometry U (fun _ => L.toLinearIsometry) (ofBounded U _) = ofBounded U _
    rw [mapIsometry_ofBounded]
    exact StepOne.ofBounded_eq_of_eventuallyEq U (.of_forall fun w => h (i w))

omit [Countable I] in
private theorem sumAxis_le (z : OmittedColumn.Space I) (hz : ‖z‖ ≤ 1)
    (k : K) (hk : ‖k‖ ≤ 1) :
    ‖(⟨WithLp.toLp 2 (z,k)⟩ : OmittedColumn.BanachSum I K)‖ ≤ 3 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (3 : ℝ))).mp
  rw [OmittedColumn.norm_sq]
  change ‖WithLp.toLp 2 (z,k)‖ ^ 2 + OmittedColumn.q I z ^ 2 ≤ 3 ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hq : OmittedColumn.q I z ≤ 2 := by
    simpa using (OmittedColumn.q_le I z).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have h₁ := (sq_le_sq₀ (norm_nonneg z) (by norm_num : 0 ≤ (1 : ℝ))).mpr hz
  have h₂ := (sq_le_sq₀ (norm_nonneg k) (by norm_num : 0 ≤ (1 : ℝ))).mpr hk
  have h₃ := (sq_le_sq₀ (apply_nonneg (OmittedColumn.q I) z) (by norm_num : 0 ≤ (2 : ℝ))).mpr hq
  change ‖z‖ ^ 2 + ‖k‖ ^ 2 + OmittedColumn.q I z ^ 2 ≤ 3 ^ 2
  linarith

omit [NoMaxOrder I] [Countable I] in
private theorem rowUnit (i : I) : ‖(row i : OmittedColumn.Space I)‖ ≤ 1 :=
  ((coordinates_orthonormal I (C I)).norm_eq_one (.inl i)).le

omit [NoMaxOrder I] [Countable I] in
private theorem colUnit (j : C I) : ‖(col j : OmittedColumn.Space I)‖ ≤ 1 :=
  ((coordinates_orthonormal I (C I)).norm_eq_one (.inr j)).le

/-- The class of the Banach row vectors indexed by a representative of the germ. -/
def sumRow (a : G I) : BanachUltrapower U (OmittedColumn.BanachSum I K) :=
  axisClass U (fun i => (⟨WithLp.toLp 2 (row i, (0 : K))⟩ : OmittedColumn.BanachSum I K)) 3
    (fun i => sumAxis_le K _ (rowUnit i) _ (by simp)) a

/-- The class of the Banach column vectors above the least point. -/
def sumColumn (a : G (C I)) : BanachUltrapower U (OmittedColumn.BanachSum I K) :=
  axisClass U (fun j => (⟨WithLp.toLp 2 (col j, (0 : K))⟩ : OmittedColumn.BanachSum I K)) 3
    (fun j => sumAxis_le K _ (colUnit j) _ (by simp)) a

omit [Countable I] in
theorem sumRow_rep (a : Ω → I) :
    ∃ h : ∀ w, ‖(⟨WithLp.toLp 2 (row (a w), (0 : K))⟩ : OmittedColumn.BanachSum I K)‖ ≤ 3,
      sumRow U K (a : G I) = ofBounded U (boundedFamily (fun w => ⟨WithLp.toLp 2 (row (a w), 0)⟩) 3 h) :=
  ⟨fun w => sumAxis_le K _ (rowUnit (a w)) _ (by simp), rfl⟩

omit [Countable I] in
theorem sumColumn_rep (b : Ω → C I) :
    ∃ h : ∀ w, ‖(⟨WithLp.toLp 2 (col (b w), (0 : K))⟩ : OmittedColumn.BanachSum I K)‖ ≤ 3,
      sumColumn U K (b : G (C I)) = ofBounded U (boundedFamily (fun w => ⟨WithLp.toLp 2 (col (b w), 0)⟩) 3 h) :=
  ⟨fun w => sumAxis_le K _ (colUnit (b w)) _ (by simp), rfl⟩

omit [Countable I] in
private theorem picture_axis {T : Type*} (v : T → OmittedColumn.Space I)
    (hv : ∀ t, ‖v t‖ ≤ 1) (a : G T) :
    AddHilbertSummand.picture (I := I) U K
        (axisClass U (fun t => (⟨WithLp.toLp 2 (v t, (0 : K))⟩ : OmittedColumn.BanachSum I K))
          3 (fun t => sumAxis_le K _ (hv t) _ (by simp)) a) =
      WithLp.toLp 2 (germVector U v hv a, (0 : BanachUltrapower U K)) := by
  let H := OmittedColumn.hilbertEquiv I K
  have hm := mapL_axisClass U H.toContinuousLinearMap
    (fun t => (⟨WithLp.toLp 2 (v t, (0 : K))⟩ : OmittedColumn.BanachSum I K))
    3 (fun t => sumAxis_le K _ (hv t) _ (by simp))
    (fun t => WithLp.toLp 2 (v t, (0 : K))) 1
    (fun t => by simpa using hv t) (fun _ => rfl) a
  change splitIso U (mapL U H.toContinuousLinearMap _) = _
  rw [hm]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact mapL_axisClass U (WithLp.fstL 2 ℝ (OmittedColumn.Space I) K)
      _ _ _ v 1 hv (fun _ => rfl) a
  · have hs := mapL_axisClass U (WithLp.sndL 2 ℝ (OmittedColumn.Space I) K)
      (fun t => WithLp.toLp 2 (v t, (0 : K))) 1 (fun t => by simpa using hv t)
      (fun _ => (0 : K)) 0 (fun _ => norm_zero.le) (fun _ => rfl) a
    refine hs.trans ?_
    induction a using Germ.inductionOn with
    | _ i =>
      apply norm_eq_zero.mp
      apply norm_ofBounded_eq U
      exact .of_forall fun _ => norm_zero

theorem sumPowerIso_row (σ : G I ≃o G J) (a : G I) :
    sumPowerIso U K σ (sumRow U K a) = sumRow U K (σ a) := by
  apply (AddHilbertSummand.picture (I := J) U K).injective
  change AddHilbertSummand.picture (I := J) U K
    ((AddHilbertSummand.picture (I := J) U K).symm
      (relabelSum U K σ (AddHilbertSummand.picture (I := I) U K (sumRow U K a)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rw [show AddHilbertSummand.picture (I := I) U K (sumRow U K a) =
    WithLp.toLp 2 (indexedRow U a, (0 : BanachUltrapower U K)) from picture_axis U K row rowUnit a]
  rw [show AddHilbertSummand.picture (I := J) U K (sumRow U K (σ a)) =
    WithLp.toLp 2 (indexedRow U (σ a), (0 : BanachUltrapower U K)) from picture_axis U K row rowUnit (σ a)]
  change WithLp.toLp 2 (orderRelabel U σ (indexedRow U a), (0 : BanachUltrapower U K)) = _
  rw [orderRelabel, hilbertOrderIso_row]

theorem sumPowerIso_column (σ : G I ≃o G J) (b : G (C I)) :
    sumPowerIso U K σ (sumColumn U K b) = sumColumn U K (relabelColumns U σ b) := by
  apply (AddHilbertSummand.picture (I := J) U K).injective
  change AddHilbertSummand.picture (I := J) U K
    ((AddHilbertSummand.picture (I := J) U K).symm
      (relabelSum U K σ (AddHilbertSummand.picture (I := I) U K (sumColumn U K b)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rw [show AddHilbertSummand.picture (I := I) U K (sumColumn U K b) =
    WithLp.toLp 2 (indexedCol U b, (0 : BanachUltrapower U K)) from picture_axis U K col colUnit b]
  rw [show AddHilbertSummand.picture (I := J) U K (sumColumn U K (relabelColumns U σ b)) =
    WithLp.toLp 2 (indexedCol U (relabelColumns U σ b), (0 : BanachUltrapower U K)) from
      picture_axis U K col colUnit (relabelColumns U σ b)]
  change WithLp.toLp 2 (orderRelabel U σ (indexedCol U b), (0 : BanachUltrapower U K)) = _
  rw [orderRelabel, hilbertOrderIso_col]

/-- The constant index germ in the order ultrapower. -/
def constIndex {S : Type*} (a : S) : G S := ((fun _ : Ω => a) : Ω → S)

theorem constIndex_covBy {S : Type*} [LinearOrder S] {a b : S} (h : a ⋖ b) :
    constIndex U a ⋖ constIndex U b := by
  refine ⟨(germ_lt_iff U _ _).mpr (.of_forall fun _ => h.lt), ?_⟩
  intro c
  induction c using Germ.inductionOn with
  | _ f =>
    intro hl hr
    have he := ((germ_lt_iff U _ _).mp hl).and ((germ_lt_iff U _ _).mp hr)
    obtain ⟨w,hw⟩ := he.exists
    exact h.2 hw.1 hw.2

omit [Countable I] [Countable J] in
theorem constIndex_chain [SuccOrder I] [SuccOrder J] (σ : G I ≃o G J) (n : ℕ) :
    σ (constIndex U (IntrinsicGeometry.chain (I := I) n)) =
      constIndex U (IntrinsicGeometry.chain (I := J) n) := by
  induction n with
  | zero => exact σ.map_bot
  | succ n ih =>
    have hl := (apply_covBy_apply_iff σ).mpr
      (constIndex_covBy U (Order.covBy_succ (IntrinsicGeometry.chain (I := I) n)))
    rw [ih] at hl
    have hr := constIndex_covBy U (Order.covBy_succ (IntrinsicGeometry.chain (I := J) n))
    exact le_antisymm (le_of_not_gt fun h => hl.2 hr.lt h)
      (le_of_not_gt fun h => hr.2 hl.lt h)

private theorem orderRelabel_const_row (σ : G I ≃o G J) {i : I} {j : J}
    (h : σ (constIndex U i) = constIndex U j) :
    orderRelabel U σ (diagonal U (row (J := C I) i)) = diagonal U (row (J := C J) j) := by
  rw [diagonal_eq_germVector U row, diagonal_eq_germVector U row]
  change orderRelabel U σ (indexedRow U (constIndex U i)) = indexedRow U (constIndex U j)
  rw [orderRelabel, hilbertOrderIso_row, h]

private theorem orderRelabel_const_col (σ : G I ≃o G J) {i : C I} {j : C J}
    (h : σ (constIndex U i.val) = constIndex U j.val) :
    orderRelabel U σ (diagonal U (col (I := I) i)) = diagonal U (col (I := J) j) := by
  rw [diagonal_eq_germVector U col, diagonal_eq_germVector U col]
  change orderRelabel U σ (indexedCol U (constIndex U i)) = indexedCol U (constIndex U j)
  rw [orderRelabel, hilbertOrderIso_col]
  congr 1
  apply colGerm_injective U
  rw [relabelColumns_val]
  exact h

private theorem sumPowerIso_diagonal (σ : G I ≃o G J) (z : OmittedColumn.Space I)
    (z' : OmittedColumn.Space J) (h : orderRelabel U σ (diagonal U z) = diagonal U z') (k : K) :
    sumPowerIso U K σ (diagonal U (⟨WithLp.toLp 2 (z,k)⟩ : OmittedColumn.BanachSum I K)) =
      diagonal U (⟨WithLp.toLp 2 (z',k)⟩ : OmittedColumn.BanachSum J K) := by
  apply (AddHilbertSummand.picture (I := J) U K).injective
  change (AddHilbertSummand.picture (I := J) U K)
    ((AddHilbertSummand.picture (I := J) U K).symm
      (relabelSum U K σ (AddHilbertSummand.picture (I := I) U K (diagonal U _)))) = _
  rw [LinearEquiv.apply_symm_apply, AddHilbertSummand.picture_diagonal, AddHilbertSummand.picture_diagonal]
  change WithLp.toLp 2 (orderRelabel U σ (diagonal U z), diagonal U k) =
    WithLp.toLp 2 (diagonal U z', diagonal U k)
  rw [h]

theorem fullPowerIso_diagonal_row (σ : G I ≃o G J) {i : I} {j : J}
    (h : σ (constIndex U i) = constIndex U j) :
    fullPowerIso U σ (diagonal U (⟨row i⟩ : StepThree.Full I)) =
      diagonal U (⟨row j⟩ : StepThree.Full J) := by
  unfold fullPowerIso
  simp only [LinearIsometryEquiv.trans_apply, mapIsometryEquiv_diagonal]
  rw [← StepThree.fullIso_row I i, LinearIsometryEquiv.symm_apply_apply]
  rw [sumPowerIso_diagonal U ℝ σ _ _ (orderRelabel_const_row U σ h)]
  rw [mapIsometryEquiv_diagonal, StepThree.fullIso_row]

theorem fullPowerIso_diagonal_col (σ : G I ≃o G J) {i : C I} {j : C J}
    (h : σ (constIndex U i.val) = constIndex U j.val) :
    fullPowerIso U σ (diagonal U (⟨col i.val⟩ : StepThree.Full I)) =
      diagonal U (⟨col j.val⟩ : StepThree.Full J) := by
  unfold fullPowerIso
  simp only [LinearIsometryEquiv.trans_apply, mapIsometryEquiv_diagonal]
  rw [← StepThree.fullIso_col I i, LinearIsometryEquiv.symm_apply_apply]
  rw [sumPowerIso_diagonal U ℝ σ _ _ (orderRelabel_const_col U σ h)]
  rw [mapIsometryEquiv_diagonal, StepThree.fullIso_col]

theorem fullPowerIso_diagonal_bot_col (σ : G I ≃o G J) :
    fullPowerIso U σ (diagonal U (⟨col (⊥ : I)⟩ : StepThree.Full I)) =
      diagonal U (⟨col (⊥ : J)⟩ : StepThree.Full J) := by
  unfold fullPowerIso
  simp only [LinearIsometryEquiv.trans_apply, mapIsometryEquiv_diagonal]
  rw [← StepThree.fullIso_bot_col I, LinearIsometryEquiv.symm_apply_apply]
  have h : orderRelabel U σ (diagonal U 0) = diagonal U 0 := by
    rw [show diagonal U (0 : OmittedColumn.Space I) = 0 from (diagonalIsometry U).map_zero,
      map_zero, show diagonal U (0 : OmittedColumn.Space J) = 0 from (diagonalIsometry U).map_zero]
  rw [sumPowerIso_diagonal U ℝ σ _ _ h]
  rw [mapIsometryEquiv_diagonal, StepThree.fullIso_bot_col]

omit [Countable I] in
private theorem fullRow_le (i : I) : ‖(⟨row i⟩ : StepThree.Full I)‖ ≤ 3 := by
  rw [← StepThree.fullIso_row I i, LinearIsometryEquiv.norm_map]
  exact sumAxis_le ℝ _ (rowUnit i) _ (by simp)

omit [Countable I] in
private theorem fullColumn_le (j : I) : ‖(⟨col j⟩ : StepThree.Full I)‖ ≤ 3 := by
  by_cases hj : j = ⊥
  · subst j
    rw [← StepThree.fullIso_bot_col I, LinearIsometryEquiv.norm_map]
    exact sumAxis_le ℝ _ (by simp) _ (by simp)
  · let j' : C I := ⟨j,bot_lt_iff_ne_bot.mpr hj⟩
    rw [show (⟨col j⟩ : StepThree.Full I) = StepThree.fullIso I ⟨WithLp.toLp 2 (col j', 0)⟩
      from (StepThree.fullIso_col I j').symm, LinearIsometryEquiv.norm_map]
    exact sumAxis_le ℝ _ (colUnit j') _ (by simp)

/-- The class of the row vectors in the full Banach ultrapower. -/
def fullRow (a : G I) : BanachUltrapower U (StepThree.Full I) :=
  axisClass U (fun i => (⟨row i⟩ : StepThree.Full I)) 3 fullRow_le a

/-- The class of the column vectors in the full Banach ultrapower, including the least column. -/
def fullColumn (b : G I) : BanachUltrapower U (StepThree.Full I) :=
  axisClass U (fun j => (⟨col j⟩ : StepThree.Full I)) 3 fullColumn_le b

omit [Countable I] in
theorem fullRow_rep (a : Ω → I) :
    ∃ h : ∀ w, ‖(⟨row (a w)⟩ : StepThree.Full I)‖ ≤ 3,
      fullRow U (a : G I) = ofBounded U (boundedFamily (fun w => ⟨row (a w)⟩) 3 h) :=
  ⟨fun w => fullRow_le (a w), rfl⟩

omit [Countable I] in
theorem fullColumn_rep (b : Ω → I) :
    ∃ h : ∀ w, ‖(⟨col (b w)⟩ : StepThree.Full I)‖ ≤ 3,
      fullColumn U (b : G I) = ofBounded U (boundedFamily (fun w => ⟨col (b w)⟩) 3 h) :=
  ⟨fun w => fullColumn_le (b w), rfl⟩

omit [Countable I] in
private theorem fullRow_fromSum (a : G I) :
    mapIsometryEquiv U (StepThree.fullIso I) (sumRow U ℝ a) = fullRow U a := by
  unfold sumRow fullRow
  apply mapIsometryEquiv_axisClass
  exact StepThree.fullIso_row I

omit [Countable I] in
private theorem fullRow_toSum (a : G I) :
    mapIsometryEquiv U (StepThree.fullIso I).symm (fullRow U a) = sumRow U ℝ a := by
  unfold sumRow fullRow
  apply mapIsometryEquiv_axisClass
  intro i
  rw [← StepThree.fullIso_row I i, LinearIsometryEquiv.symm_apply_apply]

omit [Countable I] in
private theorem fullColumn_map (b : G (C I)) :
    fullColumn U (Germ.map Subtype.val b) =
      axisClass U (fun j : C I => (⟨col j.val⟩ : StepThree.Full I))
        3 (fun j => fullColumn_le j.val) b := by
  induction b using Germ.inductionOn with
  | _ i => rfl

omit [Countable I] in
private theorem fullColumn_fromSum (b : G (C I)) :
    mapIsometryEquiv U (StepThree.fullIso I) (sumColumn U ℝ b) =
      fullColumn U (Germ.map Subtype.val b) := by
  rw [fullColumn_map]
  unfold sumColumn
  apply mapIsometryEquiv_axisClass
  exact StepThree.fullIso_col I

omit [Countable I] in
private theorem fullColumn_toSum (b : G (C I)) :
    mapIsometryEquiv U (StepThree.fullIso I).symm (fullColumn U (Germ.map Subtype.val b)) =
      sumColumn U ℝ b := by
  rw [fullColumn_map]
  unfold sumColumn
  apply mapIsometryEquiv_axisClass
  intro j
  rw [← StepThree.fullIso_col I j, LinearIsometryEquiv.symm_apply_apply]

theorem fullPowerIso_row (σ : G I ≃o G J) (a : G I) :
    fullPowerIso U σ (fullRow U a) = fullRow U (σ a) := by
  unfold fullPowerIso
  simp only [LinearIsometryEquiv.trans_apply]
  rw [fullRow_toSum, sumPowerIso_row, fullRow_fromSum]

private theorem fullColumn_bot {S : Type*} [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    fullColumn U (⊥ : G S) = diagonal U (⟨col (⊥ : S)⟩ : StepThree.Full S) := by
  change ofBounded U _ = ofBounded U _
  exact StepOne.ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

theorem fullPowerIso_column (σ : G I ≃o G J) (b : G I) :
    fullPowerIso U σ (fullColumn U b) = fullColumn U (σ b) := by
  by_cases hb : b = ⊥
  · subst b
    rw [σ.map_bot]
    rw [fullColumn_bot, fullColumn_bot]
    exact fullPowerIso_diagonal_bot_col U σ
  · have hb' : b ∈ Set.range (Germ.map (Subtype.val : C I → I) : G (C I) → G I) := by
      rw [column_indices]
      exact bot_lt_iff_ne_bot.mpr hb
    obtain ⟨b', rfl⟩ := hb'
    unfold fullPowerIso
    simp only [LinearIsometryEquiv.trans_apply]
    rw [fullColumn_toSum, sumPowerIso_column, fullColumn_fromSum, relabelColumns_val]

theorem fullEquiv_of_orderPowerIso (σ : G I ≃o G J) :
    ElementarilyEquivalent (BanachBallPower.banachPre (StepThree.Full I))
      (BanachBallPower.banachPre (StepThree.Full J)) := by
  intro φ
  let a := BanachBallPower.diagonalElementary U (StepThree.Full I)
  let b := BanachBallPower.diagonalElementary U (StepThree.Full J)
  let e := BanachBallPower.ballElementaryOfEquiv (fullPowerIso U σ)
  exact ((e.comp a).sentenceValue_eq φ).trans (b.sentenceValue_eq φ).symm

end
end YTheoryNIP.OrderPowerRelabel
