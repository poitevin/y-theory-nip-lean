import YTheoryNIP.UltrapowerBlocks
import YTheoryNIP.UltrapowerSums
import YTheoryNIP.HilbertAbsorption
import YTheoryNIP.BanachBallPower

/-! The specified canonical inclusion after adjoining a separable Hilbert summand. -/

namespace YTheoryNIP.AddHilbertSummand

open NormFormula NormFormula.BanachUltrapower
open HilbertCoordinates UltrapowerMaps OmittedColumn OmittedColumnPower UltrapowerBlocks
open ContinuousLogic ContinuousLogic.Examples Filter StepOne
open scoped NNReal ENNReal Topology

noncomputable section

set_option maxHeartbeats 650000

section GeneralPicture

variable {Ω I K : Type*} (U : Ultrafilter Ω)
variable [LinearOrder I] [OrderBot I] [NoMaxOrder I]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

local notation "P" => Power (I := I) U
local notation "KU" => BanachUltrapower U K

def picture (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] :
    BanachUltrapower U (BanachSum I K) ≃ₗ[ℝ] WithLp 2 (P × (BanachUltrapower U K)) :=
  (mapEquiv U (hilbertEquiv I K)).toLinearEquiv.trans (splitIso U).toLinearEquiv

theorem picture_diagonal (x : BanachSum I K) :
    picture (I := I) U K (diagonal U x) =
      WithLp.toLp 2 (diagonal U x.val.fst, diagonal U x.val.snd) := by
  change splitIso (E := OmittedColumn.Space I) (F := K) U
    (mapL U (hilbertEquiv I K).toContinuousLinearMap (diagonal U x)) = _
  rw [mapL_diagonal, splitIso_diagonal]
  rfl

set_option maxHeartbeats 800000 in
theorem picture_norm_sq (x : BanachUltrapower U (BanachSum I K)) :
    ‖x‖ ^ 2 = ‖picture (I := I) U K x‖ ^ 2 + qPower U (picture (I := I) U K x).fst ^ 2 := by
  let F := (mapEquiv U (hilbertEquiv I K)).toContinuousLinearMap
  let L := splitL U (E := OmittedColumn.Space I) (F := K)
  have hpic : Continuous (picture (I := I) U K) := L.continuous.comp F.continuous
  have hfst : Continuous (fun x => (picture (I := I) U K x).fst) :=
    (WithLp.fstL 2 ℝ P KU).continuous.comp hpic
  apply isClosed_property (denseRange_ofBounded (E := BanachSum I K) U)
    (isClosed_eq (continuous_norm.pow 2)
      ((hpic.norm.pow 2).add (((qPower_continuous (I := I) U).comp hfst).pow 2))) ?_ x
  intro a
  let T := (hilbertEquiv I K).toContinuousLinearMap
  let b := mapFamily (fun _ : Ω => T.toLinearMap) ‖T‖ (norm_nonneg T) (fun _ => T.le_opNorm) a
  let R := WithLp.fstL 2 ℝ (OmittedColumn.Space I) K
  let c := mapFamily (fun _ : Ω => R.toLinearMap) ‖R‖ (norm_nonneg R) (fun _ => R.le_opNorm) b
  have hb : mapL U T (ofBounded U a) = ofBounded U b := map_ofBounded U _ _ _ _ _
  have hc : (picture (I := I) U K (ofBounded U a)).fst = ofBounded U c := by
    change (splitL U (mapL U T (ofBounded U a)) : WithLp 2 (P × KU)).fst = _
    rw [hb, splitL_fst]
    exact map_ofBounded U _ _ _ _ _
  have hn : ‖picture (I := I) U K (ofBounded U a)‖ = ‖ofBounded U b‖ := by
    change ‖splitIso (E := OmittedColumn.Space I) (F := K) U (mapL U T (ofBounded U a))‖ = _
    rw [hb, LinearIsometryEquiv.norm_map]
  change ‖ofBounded U a‖ ^ 2 = ‖picture (I := I) U K (ofBounded U a)‖ ^ 2 +
    qPower U (picture (I := I) U K (ofBounded U a)).fst ^ 2
  rw [hn, hc]
  apply tendsto_nhds_unique ((tendsto_norm_ofBounded U a).pow 2)
  have h := ((tendsto_norm_ofBounded U b).pow 2).add ((tendsto_qPower U c).pow 2)
  apply h.congr
  intro n
  change ‖(a n).val‖ ^ 2 + q I (a n).val.fst ^ 2 = ‖a n‖ ^ 2
  exact (OmittedColumn.norm_sq (I := I) (K := K) (a n)).symm

end GeneralPicture

variable {I : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
variable {K X : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

local notation "KX" => WithLp 2 (K × X)

def canonical : BanachSum I K →ₗᵢ[ℝ] BanachSum I KX where
  toFun x := ⟨WithLp.toLp 2 (x.val.fst, WithLp.toLp 2 (x.val.snd, 0))⟩
  map_add' x y := by
    apply (AugmentedSpace.linearEquiv (sumQ I KX)).injective
    change WithLp.toLp 2 ((x.val + y.val).fst, WithLp.toLp 2 ((x.val + y.val).snd, 0)) =
      WithLp.toLp 2 (x.val.fst, WithLp.toLp 2 (x.val.snd, (0 : X))) +
        WithLp.toLp 2 (y.val.fst, WithLp.toLp 2 (y.val.snd, (0 : X)))
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (zero_add (0 : X)).symm
  map_smul' c x := by
    apply (AugmentedSpace.linearEquiv (sumQ I KX)).injective
    change WithLp.toLp 2 ((c • x.val).fst, WithLp.toLp 2 ((c • x.val).snd, 0)) =
      c • WithLp.toLp 2 (x.val.fst, WithLp.toLp 2 (x.val.snd, (0 : X)))
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (smul_zero c).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [OmittedColumn.norm_sq, OmittedColumn.norm_sq]
    simp [WithLp.prod_norm_sq_eq_of_L2]

variable (U : Ultrafilter ℕ)

local notation "P" => Power (I := I) U
local notation "KU" => BanachUltrapower U K
local notation "XU" => BanachUltrapower U X
private def splitA : P ≃ₗᵢ[ℝ] WithLp 2 ((A (I := I) U) × (D (I := I) U)) :=
  letI : CompleteSpace (A (I := I) U) := (isClosed_A (I := I) U).completeSpace_coe
  (A (I := I) U).orthogonalDecomposition

omit [NoMaxOrder I] in
private theorem splitA_symm (a : A (I := I) U) (d : D (I := I) U) :
    (splitA U).symm (WithLp.toLp 2 (a,d)) = a.val + d.val := by
  unfold splitA
  rw [Submodule.orthogonalDecomposition_symm_apply]
  rfl

private def shuffle {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] :
    WithLp 2 (WithLp 2 (A × WithLp 2 (B × D)) × C) ≃ₗᵢ[ℝ]
      WithLp 2 (WithLp 2 (A × B) × WithLp 2 (C × D)) where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (x.fst.fst,x.fst.snd.fst), WithLp.toLp 2 (x.snd,x.fst.snd.snd))
  invFun x := WithLp.toLp 2
    (WithLp.toLp 2 (x.fst.fst,WithLp.toLp 2 (x.fst.snd,x.snd.snd)),x.snd.fst)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (x.fst.fst,x.fst.snd.fst),
      WithLp.toLp 2 (x.snd,x.fst.snd.snd))‖ ^ 2 = ‖x‖ ^ 2
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    ring

/-- Fix the visible span and the old Hilbert summand, and absorb the new one in D. -/
def absorbPicture (d : D (I := I) U ≃ₗᵢ[ℝ] WithLp 2 ((D (I := I) U) × XU)) :
    WithLp 2 (P × KU) ≃ₗᵢ[ℝ] WithLp 2 (P × WithLp 2 (KU × XU)) :=
  ((splitA U).withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ KU)).trans
    ((((LinearIsometryEquiv.refl ℝ (A (I := I) U)).withLpProdCongr 2 d).withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ KU)).trans
      (shuffle.trans ((splitA U).symm.withLpProdCongr 2
        (LinearIsometryEquiv.refl ℝ (WithLp 2 (KU × XU))))))

omit [NoMaxOrder I] in
theorem absorbPicture_apply (d : D (I := I) U ≃ₗᵢ[ℝ] WithLp 2 ((D (I := I) U) × XU))
    (a : A (I := I) U) (b : D (I := I) U) (k : KU) :
    absorbPicture U d (WithLp.toLp 2 (a.val + b.val,k)) =
      WithLp.toLp 2 (a.val + (d b).fst.val, WithLp.toLp 2 (k,(d b).snd)) := by
  have hs : splitA U (a.val + b.val) = WithLp.toLp 2 (a,b) := by
    rw [← splitA_symm U a b, LinearIsometryEquiv.apply_symm_apply]
  change WithLp.toLp 2
    ((splitA U).symm (WithLp.toLp 2
      ((splitA U (a.val + b.val)).fst, (d (splitA U (a.val + b.val)).snd).fst)),
      WithLp.toLp 2 (k, (d (splitA U (a.val + b.val)).snd).snd)) = _
  rw [hs]
  exact congrArg (fun y => WithLp.toLp 2 (y, WithLp.toLp 2 (k,(d b).snd)))
    (splitA_symm U a (d b).fst)

omit [NoMaxOrder I] in
theorem absorbPicture_q (d : D (I := I) U ≃ₗᵢ[ℝ] WithLp 2 ((D (I := I) U) × XU))
    (x : WithLp 2 (P × KU)) :
    qPower U (absorbPicture U d x).fst = qPower U x.fst := by
  let y := splitA U x.fst
  have h : y.fst.val + y.snd.val = x.fst := by
    rw [← splitA_symm U y.fst y.snd]
    exact (splitA U).symm_apply_apply x.fst
  have hx : x = WithLp.toLp 2 (y.fst.val + y.snd.val, x.snd) := by rw [h]; rfl
  nth_rw 1 [hx]
  rw [absorbPicture_apply]
  change qPower U (y.fst.val + (d y.snd).fst.val) = qPower U x.fst
  rw [qPower_add_D U _ _ (d y.snd).fst.property, ← h, qPower_add_D U _ _ y.snd.property]

omit [NoMaxOrder I] in
theorem absorbPicture_diagonal (d : D (I := I) U ≃ₗᵢ[ℝ] WithLp 2 ((D (I := I) U) × XU))
    (z : Space I) (k : K) :
    absorbPicture U d (WithLp.toLp 2 (diagonal U z, diagonal U k)) =
      WithLp.toLp 2 (diagonal U z, WithLp.toLp 2 (diagonal U k, 0)) := by
  let a : A (I := I) U := ⟨diagonal U z, diagonal_mem_A U z⟩
  have h := absorbPicture_apply U d a 0 (diagonal U k)
  simpa [a] using h

abbrev PU1 := BanachUltrapower U (BanachSum I K)
abbrev PU2 := BanachUltrapower U (BanachSum I KX)

local notation "B1" => PU1 (I := I) (K := K) U
local notation "B2" => PU2 (I := I) (K := K) (X := X) U
local notation "DX" => D (I := I) U ≃ₗᵢ[ℝ] WithLp 2 ((D (I := I) U) × XU)

def targetPicture : B2 ≃ₗ[ℝ] WithLp 2 (P × WithLp 2 (KU × XU)) :=
  (picture (I := I) U KX).trans
    ((LinearIsometryEquiv.refl ℝ P).withLpProdCongr 2 (splitIso U)).toLinearEquiv

local notation "Tgt" => targetPicture (I := I) (K := K) (X := X) U

theorem targetPicture_diagonal (x : BanachSum I K) :
    Tgt (diagonal U (canonical (X := X) x)) =
      WithLp.toLp 2 (diagonal U x.val.fst, WithLp.toLp 2 (diagonal U x.val.snd, 0)) := by
  unfold targetPicture
  rw [LinearEquiv.trans_apply, picture_diagonal]
  change WithLp.toLp 2 (diagonal U x.val.fst,
    splitIso U (diagonal U (WithLp.toLp 2 (x.val.snd, (0 : X))))) = _
  rw [splitIso_diagonal]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [show diagonal U (0 : X) = (0 : XU) from (diagonalIsometry U).map_zero]

theorem targetPicture_norm_sq (x : B2) :
    ‖x‖ ^ 2 = ‖Tgt x‖ ^ 2 + qPower U (Tgt x).fst ^ 2 := by
  let E := (LinearIsometryEquiv.refl ℝ P).withLpProdCongr 2 (splitIso (E := K) (F := X) U)
  change ‖x‖ ^ 2 = ‖E (picture (I := I) U KX x)‖ ^ 2 + qPower U (picture (I := I) U KX x).fst ^ 2
  rw [E.norm_map]
  exact picture_norm_sq U x

def ultrapowerIsometry (d : DX) : B1 ≃ₗᵢ[ℝ] B2 where
  toLinearEquiv := (picture (I := I) U K).trans
    ((absorbPicture U d).toLinearEquiv.trans (Tgt).symm)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := targetPicture_norm_sq (K := K) (X := X) U ((Tgt).symm (absorbPicture U d (picture (I := I) U K x)))
    rw [LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, absorbPicture_q,
      ← picture_norm_sq U x] at h
    exact h

theorem ultrapowerIsometry_diagonal (d : DX) (x : BanachSum I K) :
    ultrapowerIsometry U d (diagonal U x) = diagonal U (canonical (X := X) x) := by
  apply (Tgt).injective
  change Tgt ((Tgt).symm (absorbPicture U d (picture (I := I) U K (diagonal U x)))) = _
  rw [LinearEquiv.apply_symm_apply, picture_diagonal, absorbPicture_diagonal, targetPicture_diagonal]

variable [CompleteSpace X] [TopologicalSpace.SeparableSpace X]

omit [NoMaxOrder I] in
/-- Absorption follows from the block embedding and Hilbert-basis cardinalities. -/
theorem invisible_absorption (e : ℕ ≃ I) (hU : (U : Filter ℕ) ≤ atTop) : Nonempty DX := by
  let g := intoD e U hU
  let f := g.comp (mapIsometry U (fun _ => separableIsometry (H := X)))
  exact @exists_absorption (D (I := I) U) _ _
    (A (I := I) U).isClosed_orthogonal.completeSpace_coe XU _ _ _ f
    (g.comp (diagonalIsometry U))

private theorem diagonal_ball_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℚ≥0) (x : RationalNormBall E r) :
    (BanachBallPower.diagonalElementary U E r x).val = diagonal U x.val := by
  rw [BanachBallPower.diagonalElementary_val, diagonal]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

omit [CompleteSpace X] [TopologicalSpace.SeparableSpace X] in
/-- Łoś and the explicit commuting diagonal identify the canonical ball embedding as elementary. -/
theorem canonical_isElementary_of_absorption (d : DX) :
    (BanachBallPower.ballEmbedding (canonical (I := I) (K := K) (X := X))).IsElementary := by
  let E := BanachSum I K
  let F := BanachSum I KX
  let dE := BanachBallPower.diagonalElementary U E
  let dF := BanachBallPower.diagonalElementary U F
  let T : B1 ≃ₗᵢ[ℝ] B2 := ultrapowerIsometry (K := K) U d
  let e := BanachBallPower.ballElementaryOfEquiv T
  let f := BanachBallPower.ballEmbedding (canonical (I := I) (K := K) (X := X))
  intro n Γ φ a
  have h (i : Fin n) : e (Γ i) (dE (Γ i) (a i)) = dF (Γ i) (f (Γ i) (a i)) := by
    apply Subtype.ext
    change T ((dE (Γ i) (a i)).val) = (dF (Γ i) (f (Γ i) (a i))).val
    rw [show (dE (Γ i) (a i)).val = diagonal U (a i).val from diagonal_ball_val U _ _,
      ultrapowerIsometry_diagonal]
    exact (diagonal_ball_val U (Γ i) (f (Γ i) (a i))).symm
  have he := (e.comp dE).map_formula φ a
  have hf := dF.map_formula φ (f.mapAssignment a)
  change φ.realize (BanachBallPower.banachPre E) a =
    φ.realize (BanachBallPower.analyticPowerPre U F) (fun i => e (Γ i) (dE (Γ i) (a i))) at he
  change φ.realize (BanachBallPower.banachPre F) (f.mapAssignment a) =
    φ.realize (BanachBallPower.analyticPowerPre U F) (fun i => dF (Γ i) (f (Γ i) (a i))) at hf
  rw [show (fun i => e (Γ i) (dE (Γ i) (a i))) =
    (fun i => dF (Γ i) (f (Γ i) (a i))) from funext h] at he
  exact he.trans hf.symm

/-- Lemma 3.8. The canonical inclusion is elementary for this order presentation. -/
theorem addHilbertSummand [Countable I] :
    (BanachBallPower.ballEmbedding (canonical (I := I) (K := K) (X := X))).IsElementary := by
  letI : Infinite I := NoMaxOrder.infinite
  let e : ℕ ≃ I := Classical.choice inferInstance
  obtain ⟨U, hU⟩ := exists_nonprincipal
  obtain ⟨d⟩ := invisible_absorption (X := X) U e hU
  intro n Γ φ a
  exact canonical_isElementary_of_absorption (I := I) (K := K) (X := X) U d φ a


end
end YTheoryNIP.AddHilbertSummand
