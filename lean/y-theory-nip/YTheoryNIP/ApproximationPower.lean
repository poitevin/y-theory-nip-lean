import YTheoryNIP.PowerTupleType
import YTheoryNIP.SuccessorInclusion
import YTheoryNIP.StepOneBallUltrapower

/-! Passing concrete rational-ball assignments to the split Hilbert picture
used by the finite ultrapower positions. -/

namespace YTheoryNIP.ApproximationPower

open NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph
open OmittedColumnPower FinitePowerCoordinates HilbertCoordinates UltrapowerMaps
open Filter ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 700000

abbrev Space := OmittedColumn.BanachSum ℕ ℝ
abbrev Hilbert := OmittedColumn.HilbertSum ℕ ℝ
abbrev Col := OmittedColumn.Columns ℕ

def recode : Y ≃ₗᵢ[ℝ] Space :=
  SuccessorInclusion.naturalCoordinates.symm.trans (StepThree.fullIso ℕ).symm

def factorHilbert (x : Y) : Hilbert := (recode x).val

theorem factorHilbert_eq (x : Y) :
    factorHilbert x = (StepThree.fullHilbertIso ℕ).symm x.toHilbert := rfl

theorem factorHilbert_gram (x y : Y) :
    ⟪factorHilbert x,factorHilbert y⟫ = ⟪x.toHilbert,y.toHilbert⟫ := by
  rw [factorHilbert_eq, factorHilbert_eq, LinearIsometryEquiv.inner_map_map]

private theorem reassemble (x : Y) :
    StepThree.fullHilbertIso ℕ (factorHilbert x) = x.toHilbert := by
  rw [factorHilbert_eq, LinearIsometryEquiv.apply_symm_apply]

theorem factorHilbert_row (x : Y) (i : ℕ) :
    ⟪(factorHilbert x).fst,row i⟫ = x.toHilbert.fst i := by
  rw [inner_row]
  have h := congrArg (fun z : HilbertSpace => z.fst i) (reassemble x)
  change (factorHilbert x).fst.fst i = x.toHilbert.fst i at h
  exact h

theorem factorHilbert_col (x : Y) (i : Col) :
    ⟪(factorHilbert x).fst,col i⟫ = x.toHilbert.snd i.val := by
  rw [inner_col]
  have h := congrArg (fun z : HilbertSpace => z.snd i.val) (reassemble x)
  change StepThree.columnsIso ℕ (WithLp.toLp 2 ((factorHilbert x).fst.snd,(factorHilbert x).snd)) i.val = _ at h
  rw [StepThree.columnsIso_left ℕ _ i] at h
  exact h

theorem factorHilbert_least (x : Y) : (factorHilbert x).snd = x.toHilbert.snd 0 := by
  have h := congrArg (fun z : HilbertSpace => z.snd 0) (reassemble x)
  change StepThree.columnsIso ℕ (WithLp.toLp 2 ((factorHilbert x).fst.snd,(factorHilbert x).snd)) ⊥ = _ at h
  rw [StepThree.columnsIso_least] at h
  exact h

variable (U : Ultrafilter ℕ)

private def recodeBall (r : ℚ≥0) : RationalNormBall Y r → RationalNormBall Space r :=
  rationalNormBallMap recode.toLinearIsometry r

/-- The point represented by the concrete family, in the analytic Banach
ultrapower after separating the least column. -/
def point (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    RationalNormBall (BanachUltrapower U Space) r :=
  BanachBallPower.ballPowerIso U Space r
    (BanachBallPower.ballClass U Space r (recodeBall r ∘ x))

theorem point_val (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    (point U r x).val = ofBounded U (BanachBallPower.banachFamily U Space r (recodeBall r ∘ x)) :=
  BanachBallPower.ballToBanach_ballClass U Space r _

/-- Łoś for all pure formulas, with the bounded quantifiers on their indicated sorts. -/
theorem tendsto_formula {n : ℕ} {Γ : Context language n} (φ : Formula language Γ)
    (x : ∀ i : Fin n, ℕ → RationalNormBall Y (Γ i)) :
    Tendsto (fun w => (φ.realize concreteY (fun i => x i w) : ℝ)) U
      (𝓝 (φ.realize (BanachBallPower.analyticPowerPre U Space) (fun i => point U (Γ i) (x i)) : ℝ)) := by
  let y (i : Fin n) := recodeBall (Γ i) ∘ x i
  let e := BanachBallPower.ballElementaryOfEquiv recode
  let z := BanachBallPower.ballPowerIso U Space
  have h := ReducedProduct.formula_realize_completed U
    (fun _ => BanachBallPower.banachPre Space) φ y
  change φ.realize _ (fun i => BanachBallPower.ballClass U Space (Γ i) (y i)) =
    TruthValue.ultralimit U (fun w => φ.realize (BanachBallPower.banachPre Space) (fun i => y i w)) at h
  have he := (ElementaryEmbedding.ofIsomorphism z).map_formula φ
    (fun i => BanachBallPower.ballClass U Space (Γ i) (y i))
  change _ = φ.realize (BanachBallPower.analyticPowerPre U Space) (fun i => point U (Γ i) (x i)) at he
  rw [← he, h]
  apply (continuous_subtype_val.continuousAt.tendsto.comp (Ultralimit.tendsto_along _ _)).congr
  intro w
  exact congrArg Subtype.val (e.map_formula φ (fun i => x i w)).symm

private def hfamily (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    lp (fun _ : ℕ => Hilbert) ∞ :=
  let T := (OmittedColumn.hilbertEquiv ℕ ℝ).toContinuousLinearMap
  mapFamily (fun _ : ℕ => T.toLinearMap) ‖T‖ (norm_nonneg _) (fun _ => T.le_opNorm)
    (BanachBallPower.banachFamily U Space r (recodeBall r ∘ x))

private theorem hfamily_apply (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) (w : ℕ) :
    hfamily U r x w = factorHilbert (x w).val := rfl

private theorem picture_eq (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    PowerTupleType.picture U (point U r x).val = splitIso U (ofBounded U (hfamily U r x)) := by
  rw [point_val]
  change splitIso U (mapL U (OmittedColumn.hilbertEquiv ℕ ℝ).toContinuousLinearMap
    (ofBounded U (BanachBallPower.banachFamily U Space r (recodeBall r ∘ x)))) = _
  rw [mapL, map_ofBounded]
  rfl

private def mappedFamily {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Hilbert →L[ℝ] F) (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    lp (fun _ : ℕ => F) ∞ :=
  mapFamily (fun _ : ℕ => T.toLinearMap) ‖T‖ (norm_nonneg _) (fun _ => T.le_opNorm) (hfamily U r x)

private abbrev fstFamily := mappedFamily U (WithLp.fstL 2 ℝ (OmittedColumn.Space ℕ) ℝ)
private abbrev sndFamily := mappedFamily U (WithLp.sndL 2 ℝ (OmittedColumn.Space ℕ) ℝ)

private theorem picture_fst (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    (PowerTupleType.picture U (point U r x).val).fst = ofBounded U (fstFamily U r x) := by
  rw [picture_eq]
  change (splitL U (ofBounded U (hfamily U r x))).fst = _
  rw [splitL_fst, mapL, map_ofBounded]
  rfl

theorem picture_snd (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) :
    (PowerTupleType.picture U (point U r x).val).snd = ofBounded U (sndFamily U r x) := by
  rw [picture_eq]
  change (splitL U (ofBounded U (hfamily U r x))).snd = _
  rw [splitL_snd, mapL, map_ofBounded]
  rfl

theorem tendsto_gram (r s : ℚ≥0) (x : ℕ → RationalNormBall Y r) (y : ℕ → RationalNormBall Y s) :
    Tendsto (fun w => ⟪(x w).val.toHilbert,(y w).val.toHilbert⟫) U
      (𝓝 ⟪PowerTupleType.picture U (point U r x).val,PowerTupleType.picture U (point U s y).val⟫) := by
  let L := splitIso (E := OmittedColumn.Space ℕ) (F := ℝ) U
  have preserves_inner (a b : BanachUltrapower U Hilbert) : ⟪L a,L b⟫ = ⟪a,b⟫ :=
    inner_eq_of_norm_add (L.norm_map _) (L.norm_map _) (by rw [← map_add]; exact L.norm_map _)
  rw [picture_eq, picture_eq]
  change Tendsto _ (U : Filter ℕ) (𝓝 ⟪L _,L _⟫)
  rw [preserves_inner]
  apply (StepOne.tendsto_inner_ofBounded U (hfamily U r x) (hfamily U s y)).congr
  intro w
  exact factorHilbert_gram (x w).val (y w).val

theorem tendsto_row (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) (f : ℕ → ℕ) :
    Tendsto (fun w => (x w).val.toHilbert.fst (f w)) U
      (𝓝 (PowerTupleType.coeff U (point U r x).val (.inl (f : GermOf U ℕ)))) := by
  unfold PowerTupleType.coeff
  rw [picture_fst]
  change Tendsto _ (U : Filter ℕ) (𝓝 ⟪ofBounded U (fstFamily U r x), indexedRow U (f : GermOf U ℕ)⟫)
  rw [indexedRow, germVector_rep]
  apply (StepOne.tendsto_inner_ofBounded U _ _).congr
  intro w
  exact factorHilbert_row (x w).val (f w)

theorem tendsto_col (r : ℚ≥0) (x : ℕ → RationalNormBall Y r) (f : ℕ → Col) :
    Tendsto (fun w => (x w).val.toHilbert.snd (f w).val) U
      (𝓝 (PowerTupleType.coeff U (point U r x).val (.inr (f : GermOf U Col)))) := by
  unfold PowerTupleType.coeff
  rw [picture_fst]
  change Tendsto _ (U : Filter ℕ) (𝓝 ⟪ofBounded U (fstFamily U r x), indexedCol U (f : GermOf U Col)⟫)
  rw [indexedCol, germVector_rep]
  apply (StepOne.tendsto_inner_ofBounded U _ _).congr
  intro w
  exact factorHilbert_col (x w).val (f w)

theorem picture_snd_eq_of_tendsto {r : ℚ≥0} (x y : ℕ → RationalNormBall Y r)
    (h : Tendsto (fun w => |(x w).val.toHilbert.snd 0 - (y w).val.toHilbert.snd 0|) U (𝓝 0)) :
    (PowerTupleType.picture U (point U r x).val).snd = (PowerTupleType.picture U (point U r y).val).snd := by
  rw [picture_snd,picture_snd, ← sub_eq_zero, ← StepOne.ofBounded_sub]
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_norm_ofBounded U _)
  apply h.congr
  intro w
  change |(x w).val.toHilbert.snd 0 - (y w).val.toHilbert.snd 0| =
    |(factorHilbert (x w).val).snd - (factorHilbert (y w).val).snd|
  rw [factorHilbert_least,factorHilbert_least]

end
end YTheoryNIP.ApproximationPower
