import YTheoryNIP.StepThree
import YTheoryNIP.RecoveredBanach

/-! Intrinsic norm recovery for the concrete omitted-column models. -/

namespace YTheoryNIP.StepFour

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula OmittedColumn
open HilbertCoordinates
open scoped ENNReal NNReal

noncomputable section

variable (I K : Type*) [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def zeroColumn : L2 (Columns I) →ₗᵢ[ℝ] L2 I := by
  let f : L2 (Columns I) →ₗᵢ[ℝ] WithLp 2 (L2 (Columns I) × ℝ) :=
    { toFun := fun v => WithLp.toLp 2 (v, (0 : ℝ))
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        exact Prod.ext rfl (zero_add (0 : ℝ)).symm
      map_smul' := by
        intro r x
        apply WithLp.ofLp_injective 2
        exact Prod.ext rfl (smul_zero r).symm
      norm_map' := fun v => WithLp.norm_toLp_fst 2 _ _ v }
  exact (StepThree.columnsIso I).toLinearIsometry.comp f

private def pad : HilbertSum I K →ₗᵢ[ℝ] IntrinsicGeometry.Space I K :=
  ((LinearIsometry.id : L2 I →ₗᵢ[ℝ] L2 I).withLpProdMap 2 (zeroColumn I)).withLpProdMap
    2 (LinearIsometry.id : K →ₗᵢ[ℝ] K)

omit [NoMaxOrder I] [SuccOrder I] in
private theorem pad_least (x : HilbertSum I K) : (pad I K x).fst.snd ⊥ = 0 :=
  StepThree.columnsIso_least I x.fst.snd 0

omit [NoMaxOrder I] [SuccOrder I] in
private theorem pad_q (x : HilbertSum I K) :
    IntrinsicGeometry.q (pad I K x) = q I x.fst := by
  rw [IntrinsicGeometry.q_apply, q_apply]
  let e : IntrinsicGeometry.Pair I ≃ CellGraph.Cell I :=
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p => ⟨(p.row, p.col), p.row_lt_col⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by intro p; cases p; rfl }
  apply e.iSup_congr
  intro p
  symm
  change |x.fst.fst p.val.1 + StepThree.columnsIso I (WithLp.toLp 2 (x.fst.snd, (0 : ℝ))) p.val.2| =
    |x.fst.fst p.val.1 + x.fst.snd ⟨p.val.2, bot_lt_of_lt p.property⟩|
  rw [StepThree.columnsIso_left _ _ ⟨p.val.2, bot_lt_of_lt p.property⟩]
  rfl

omit [NoMaxOrder I] [SuccOrder I] in
private theorem pad_norm (x : BanachSum I K) :
    IntrinsicGeometry.banachNorm (pad I K x.val) = ‖x‖ := by
  apply (sq_eq_sq₀ (show 0 ≤ IntrinsicGeometry.banachNorm (pad I K x.val) from Real.sqrt_nonneg _) (norm_nonneg x)).mp
  rw [IntrinsicGeometry.banachNorm, NormFormula.augmentedNorm_sq, LinearIsometry.norm_map,
    pad_q, OmittedColumn.norm_sq]

private def padBall (R : ℚ≥0) : RationalNormBall (BanachSum I K) R ≃
    IntrinsicGeometry.Ball I K (R : ℝ) := by
  apply Equiv.ofBijective (fun x => ⟨pad I K x.val.val, pad_least I K _, by
    rw [pad_norm]; exact x.property⟩)
  constructor
  · intro x y h
    exact Subtype.ext ((NormFormula.AugmentedSpace.linearEquiv (sumQ I K)).injective
      ((pad I K).injective (congrArg Subtype.val h)))
  · intro y
    let v := (StepThree.columnsIso I).symm y.val.fst.snd
    have hv : v.snd = 0 := by
      have he : (StepThree.columnsIso I v) (⊥ : I) = 0 := by
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact y.property.1
      exact (StepThree.columnsIso_least I v.fst v.snd).symm.trans he
    let x : BanachSum I K := ⟨WithLp.toLp 2 (WithLp.toLp 2 (y.val.fst.fst, v.fst), y.val.snd)⟩
    have hx : pad I K x.val = y.val := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · change StepThree.columnsIso I (WithLp.toLp 2 (v.fst, (0 : ℝ))) = _
          have hz : WithLp.toLp 2 (v.fst, (0 : ℝ)) = v :=
            WithLp.ofLp_injective 2 (Prod.ext rfl hv.symm)
          exact (congrArg (StepThree.columnsIso I) hz).trans
            ((StepThree.columnsIso I).apply_symm_apply _)
      · rfl
    exact ⟨⟨x, by rw [← pad_norm I K x, hx]; exact y.property.2⟩, Subtype.ext hx⟩

omit [NoMaxOrder I] [SuccOrder I] in
private theorem pad_difference (t : ℝ) (z x : BanachSum I K) :
    IntrinsicGeometry.secondDifference IntrinsicGeometry.banachNorm t
      (pad I K z.val) (pad I K x.val) =
    IntrinsicGeometry.secondDifference (fun y : BanachSum I K => ‖y‖) t z x := by
  have hp : pad I K z.val + t • pad I K x.val = pad I K (z + t • x).val := by
    rw [← LinearIsometry.map_smul, ← LinearIsometry.map_add]; rfl
  have hm : pad I K z.val - t • pad I K x.val = pad I K (z - t • x).val := by
    rw [← LinearIsometry.map_smul, ← LinearIsometry.map_sub]; rfl
  simp only [IntrinsicGeometry.secondDifference, hp, hm, pad_norm]

set_option maxHeartbeats 1000000 in
theorem eval_hilbertSquareFormula_sum (R : ℚ≥0) (hR : 0 < R)
    (x : RationalNormBall (BanachSum I K) R) :
    ((hilbertSquareFormula R).realize (banachModel (BanachSum I K)) (fun _ => x) : ℝ) =
      squareScale R * ‖x.val.val‖ ^ 2 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  apply eval_hilbertSquareFormula_of_inf R hR x
  · intro z
    rw [← pad_difference, step_real]
    have ht : (1 / (4 * (R : ℝ))) ≠ 0 := by positivity
    exact (sq_nonneg _).trans (IntrinsicGeometry.le_secondDifference
      (IntrinsicGeometry.q (I := I) (K := K)) ht (pad I K z.val.val) (pad I K x.val.val))
  · calc
      _ = ⨅ z : IntrinsicGeometry.Ball I K 3,
          IntrinsicGeometry.secondDifference IntrinsicGeometry.banachNorm (1 / (4 * (R : ℝ)))
            z.val (padBall I K R x).val := by
        apply (padBall I K 3).iInf_congr
        intro z
        exact (pad_difference I K _ _ _)
      _ = ‖x.val.val‖ ^ 2 := by
        rw [IntrinsicGeometry.inf_secondDifference hR']
        change ‖pad I K x.val.val‖ ^ 2 = _
        rw [LinearIsometry.norm_map]

theorem recover_h_sum (hM : Theory.Models theoryY (banachModel (BanachSum I K)))
    (x : BanachSum I K) : recover .hilbert x = ‖x.val‖ := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  let y : RationalNormBall (BanachSum I K) R := ⟨x, hx⟩
  rw [recover_eq_ball .hilbert hM hR y]
  change Real.sqrt (hilbertSquareValue (banachModel (BanachSum I K)) R y) = _
  rw [hilbertSquareValue, eval_hilbertSquareFormula_sum I K R hR, mul_comm,
    mul_div_cancel_right₀ _ (squareScale_pos R hR).ne', Real.sqrt_sq (norm_nonneg _)]

theorem recover_q_sum (hM : Theory.Models theoryY (banachModel (BanachSum I K)))
    (x : BanachSum I K) : recover .seminorm x = q I x.val.fst := by
  apply (sq_eq_sq₀ (recover_nonneg _ _) (apply_nonneg (q I) _)).mp
  have h := recover_decomposition hM x
  rw [recover_h_sum I K hM, OmittedColumn.norm_sq] at h
  linarith

end
end YTheoryNIP.StepFour
