import YTheoryNIP.AddHilbertSummand
import YTheoryNIP.IntrinsicFormula
import YTheoryNIP.OrderPresentation

/-! Step 3 and the inclusion along the omitted least column. -/

namespace YTheoryNIP.StepThree

open NormFormula HilbertCoordinates OmittedColumn AddHilbertSummand
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped ENNReal NNReal

noncomputable section

section CoordinateSpaces

variable (I : Type*) [LinearOrder I] [OrderBot I] [NoMaxOrder I]

abbrev Base := AugmentedSpace (q I)
abbrev ZeroHilbert := ↥(⊥ : Submodule ℝ ℝ)

/-- A Hilbert isometry preserving the seminorm induces an isometry of the augmented norms. -/
def renorm {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (p : Seminorm ℝ H) (q : Seminorm ℝ G) (e : H ≃ₗᵢ[ℝ] G)
    (h : ∀ x, q (e x) = p x) : AugmentedSpace p ≃ₗᵢ[ℝ] AugmentedSpace q where
  toLinearEquiv := (AugmentedSpace.linearEquiv p).trans
    (e.toLinearEquiv.trans (AugmentedSpace.linearEquiv q).symm)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change augmentedNorm q (e x.val) ^ 2 = augmentedNorm p x.val ^ 2
    rw [augmentedNorm_sq, augmentedNorm_sq, LinearIsometryEquiv.norm_map, h]

private def dropLeftZero (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    WithLp 2 (ZeroHilbert × H) ≃ₗᵢ[ℝ] H where
  toFun x := x.snd
  invFun x := WithLp.toLp 2 (0, x)
  left_inv x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, Subsingleton.elim x.fst 0]
    simp

private def dropRightZero (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    WithLp 2 (H × ZeroHilbert) ≃ₗᵢ[ℝ] H where
  toFun x := x.fst
  invFun x := WithLp.toLp 2 (x, 0)
  left_inv x := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, Subsingleton.elim x.snd 0]
    simp

/-- Remove the zero Hilbert summand from the omitted-column model. -/
def baseEquiv : BanachSum I ZeroHilbert ≃ₗᵢ[ℝ] Base I :=
  renorm (sumQ I ZeroHilbert) (q I) (dropRightZero (Space I)) (fun _ => rfl)

abbrev FullSpace := Coordinates I I

def fullQ : Seminorm ℝ (FullSpace I) :=
  CoordinateSeminorm.seminorm (fun p : CellGraph.Cell I => (p.row,p.col))

abbrev Full := AugmentedSpace (fullQ I)

private def scalarIso : ℝ ≃ₗᵢ[ℝ] L2 Unit :=
  LinearIsometryEquiv.ofSurjective
    (LinearIsometry.toSpanSingleton ℝ (L2 Unit) ((unit_orthonormal Unit).norm_eq_one ())) (by
      intro x
      refine ⟨x (), ?_⟩
      apply lp.ext
      funext i
      cases i
      rw [LinearIsometry.toSpanSingleton_apply]
      simp [lp.coeFn_smul, Pi.smul_apply, unit_apply])

private def columnIndices : (Columns I ⊕ Unit) ≃ I := by
  classical
  let e : Unit ≃ {a : I // ¬ (⊥ : I) < a} :=
    { toFun := fun _ => ⟨⊥, lt_irrefl _⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (le_antisymm bot_le (le_of_not_gt x.property)) }
  exact ((Equiv.refl (Columns I)).sumCongr e).trans (Equiv.sumCompl (fun i : I => ⊥ < i))

omit [NoMaxOrder I] in
private theorem columnIndices_left (j : Columns I) : columnIndices I (.inl j) = j.val := rfl

omit [NoMaxOrder I] in
private theorem columnIndices_right : columnIndices I (.inr ()) = (⊥ : I) := rfl

def columnsIso : WithLp 2 (L2 (Columns I) × ℝ) ≃ₗᵢ[ℝ] L2 I :=
  (((LinearIsometryEquiv.refl ℝ (L2 (Columns I))).withLpProdCongr 2 scalarIso).trans
    (productBasis (Columns I) Unit).repr).trans (reindexL2 (columnIndices I))

omit [NoMaxOrder I] in
theorem columnsIso_left (x : WithLp 2 (L2 (Columns I) × ℝ)) (j : Columns I) :
    columnsIso I x j.val = x.fst j := by
  rw [← columnIndices_left I j]
  change reindexL2 (columnIndices I) ((productBasis (Columns I) Unit).repr
    (WithLp.toLp 2 (x.fst, scalarIso x.snd))) (columnIndices I (.inl j)) = _
  rw [reindexL2_apply, productBasis_row]
  rfl

omit [NoMaxOrder I] in
theorem columnsIso_least (x : L2 (Columns I)) (t : ℝ) :
    columnsIso I (WithLp.toLp 2 (x, t)) (⊥ : I) = t := by
  rw [← columnIndices_right I]
  change reindexL2 (columnIndices I) ((productBasis (Columns I) Unit).repr
    (WithLp.toLp 2 (x, scalarIso t))) (columnIndices I (.inr ())) = _
  rw [reindexL2_apply, productBasis_col]
  change (LinearIsometry.toSpanSingleton ℝ (L2 Unit) ((unit_orthonormal Unit).norm_eq_one ()) t) () = _
  rw [LinearIsometry.toSpanSingleton_apply]
  simp [lp.coeFn_smul, Pi.smul_apply, unit_apply]

private def rearrange : HilbertSum I ℝ ≃ₗᵢ[ℝ]
    WithLp 2 (L2 I × WithLp 2 (L2 (Columns I) × ℝ)) where
  toFun x := WithLp.toLp 2 (x.fst.fst, WithLp.toLp 2 (x.fst.snd, x.snd))
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.fst, x.snd.fst), x.snd.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (x.fst.fst, WithLp.toLp 2 (x.fst.snd,x.snd))‖ ^ 2 = ‖x‖ ^ 2
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    ring

def fullHilbertIso : HilbertSum I ℝ ≃ₗᵢ[ℝ] FullSpace I :=
  (rearrange I).trans ((LinearIsometryEquiv.refl ℝ (L2 I)).withLpProdCongr 2 (columnsIso I))

/-- Separates the least column, whose coefficient does not occur in any ordered cell. -/
def fullIso : BanachSum I ℝ ≃ₗᵢ[ℝ] Full I :=
  renorm _ _ (fullHilbertIso I) (by
    intro x
    change fullQ I (fullHilbertIso I x) = q I x.fst
    rw [fullQ, CoordinateSeminorm.seminorm_apply, q_apply]
    congr 1
    funext p
    change |x.fst.fst p.row + columnsIso I (WithLp.toLp 2 (x.fst.snd,x.snd)) p.col| =
      |x.fst.fst p.row + x.fst.snd ⟨p.col, bot_lt_of_lt p.row_lt_col⟩|
    have h := columnsIso_left I (WithLp.toLp 2 (x.fst.snd,x.snd))
      ⟨p.col, bot_lt_of_lt p.row_lt_col⟩
    exact congrArg (fun t => |x.fst.fst p.row + t|) h)

omit [NoMaxOrder I] in
theorem fullIso_row (i : I) :
    fullIso I ⟨WithLp.toLp 2 (row i, (0 : ℝ))⟩ = ⟨row i⟩ := by
  apply (AugmentedSpace.linearEquiv (fullQ I)).injective
  change WithLp.toLp 2 (unit i, columnsIso I 0) = WithLp.toLp 2 (unit i, 0)
  rw [map_zero]

omit [NoMaxOrder I] in
theorem fullIso_col (j : Columns I) :
    fullIso I ⟨WithLp.toLp 2 (col j, (0 : ℝ))⟩ = ⟨col j.val⟩ := by
  classical
  apply (AugmentedSpace.linearEquiv (fullQ I)).injective
  change WithLp.toLp 2 ((0 : L2 I), columnsIso I (WithLp.toLp 2 (unit j, 0))) =
    WithLp.toLp 2 (0, unit j.val)
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  apply lp.ext
  funext i
  by_cases hi : i = ⊥
  · subst i
    rw [columnsIso_least, unit_apply, if_neg j.property.ne']
  · have h : ⊥ < i := bot_lt_iff_ne_bot.mpr hi
    rw [columnsIso_left I _ ⟨i,h⟩]
    change unit j ⟨i,h⟩ = unit j.val i
    simp [unit_apply, Subtype.ext_iff]

omit [NoMaxOrder I] in
theorem fullIso_bot_col :
    fullIso I ⟨WithLp.toLp 2 ((0 : Space I), (1 : ℝ))⟩ = ⟨col (⊥ : I)⟩ := by
  classical
  apply (AugmentedSpace.linearEquiv (fullQ I)).injective
  change WithLp.toLp 2 ((0 : L2 I), columnsIso I (WithLp.toLp 2 (0, 1))) =
    WithLp.toLp 2 (0, unit (⊥ : I))
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  apply lp.ext
  funext i
  by_cases hi : i = ⊥
  · subst i
    rw [columnsIso_least, unit_apply, if_pos rfl]
  · have h : ⊥ < i := bot_lt_iff_ne_bot.mpr hi
    rw [columnsIso_left I _ ⟨i,h⟩, unit_apply, if_neg (Ne.symm hi)]
    rfl

end CoordinateSpaces

variable (I : Type*) [LinearOrder I] [OrderBot I] [NoMaxOrder I]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private def sumEquiv : BanachSum I (WithLp 2 (ZeroHilbert × K)) ≃ₗᵢ[ℝ] BanachSum I K :=
  renorm _ _ ((LinearIsometryEquiv.refl ℝ (Space I)).withLpProdCongr 2 (dropLeftZero K))
    (fun _ => rfl)

variable [Countable I] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

/-- The inclusion of the omitted-column space with zero Hilbert coordinate. -/
def baseInclusion : Base I →ₗᵢ[ℝ] BanachSum I K :=
  (sumEquiv (K := K) I).toLinearIsometry.comp
    ((canonical (I := I) (K := ZeroHilbert) (X := K)).comp (baseEquiv I).symm.toLinearIsometry)

omit [NoMaxOrder I] [Countable I] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] in
theorem baseInclusion_val (x : Base I) :
    (baseInclusion (K := K) I x).val = WithLp.toLp 2 (x.val, 0) := rfl

def baseElementary : ElementaryEmbedding (BanachBallPower.banachPre (Base I))
    (BanachBallPower.banachPre (BanachSum I K)) :=
  (BanachBallPower.ballElementaryOfEquiv (sumEquiv (K := K) I)).comp
    (({ toEmbedding := BanachBallPower.ballEmbedding (canonical (I := I) (K := ZeroHilbert) (X := K))
        map_formula := addHilbertSummand } :
        ElementaryEmbedding (BanachBallPower.banachPre (BanachSum I ZeroHilbert))
          (BanachBallPower.banachPre (BanachSum I (WithLp 2 (ZeroHilbert × K))))).comp
      (BanachBallPower.ballElementaryOfEquiv (baseEquiv I).symm))

theorem baseElementary_val (r : ℚ≥0) (x : RationalNormBall (Base I) r) :
    (baseElementary (K := K) I r x).val = baseInclusion I x.val := rfl

def fullElementary : ElementaryEmbedding (BanachBallPower.banachPre (Base I))
    (BanachBallPower.banachPre (Full I)) :=
  (BanachBallPower.ballElementaryOfEquiv (fullIso I)).comp (baseElementary (K := ℝ) I)

theorem fullElementary_least (r : ℚ≥0) (x : RationalNormBall (Base I) r) :
    (fullElementary I r x).val.val.snd (⊥ : I) = 0 :=
  columnsIso_least I x.val.val.snd 0

theorem fullElementary_column (r : ℚ≥0) (x : RationalNormBall (Base I) r) (j : Columns I) :
    (fullElementary I r x).val.val.snd j.val = x.val.val.snd j :=
  columnsIso_left I (WithLp.toLp 2 (x.val.val.snd, (0 : ℝ))) j

theorem fullElementary_row (r : ℚ≥0) (x : RationalNormBall (Base I) r) :
    (fullElementary I r x).val.val.fst = x.val.val.fst := rfl

/-- Step 3, with the elementary equivalence of the full model as the Lemma 3.7 input. -/
theorem stepThree
    (h37 : ElementarilyEquivalent (BanachBallPower.banachPre (Full I)) concreteY) :
    Theory.Models theoryY (BanachBallPower.banachPre (BanachSum I K)) := by
  have hm : Theory.Models theoryY (BanachBallPower.banachPre (Full I)) := by
    intro c hc
    cases c with
    | upper φ b =>
      change (Formula.sentenceValue φ (BanachBallPower.banachPre (Full I)) : ℝ) ≤ (b : ℚ)
      rw [h37 φ]
      exact hc
    | lower φ b =>
      change ((b : ℚ) : ℝ) ≤ (Formula.sentenceValue φ (BanachBallPower.banachPre (Full I)) : ℝ)
      rw [h37 φ]
      exact hc
  exact ((baseElementary (K := K) I).models_iff theoryY).mp
    (((fullElementary I).models_iff theoryY).mpr hm)


/-- The manuscript hypotheses imply the order presentation required by Lemma 3.8. -/
theorem addHilbertSummand_modelsNat {J : Type*} [LinearOrder J] [Countable J]
    {H H₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁]
    (h : OrderPresentation.ModelsNat J) :
    letI : OrderBot J := OrderPresentation.orderBotOfModelsNat h
    letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat h
    (BanachBallPower.ballEmbedding
      (canonical (I := J) (K := H) (X := H₁))).IsElementary := by
  letI : OrderBot J := OrderPresentation.orderBotOfModelsNat h
  letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat h
  intro n Γ φ a
  exact addHilbertSummand (I := J) (K := H) (X := H₁) φ a

/-- Step 3 for a countable model of the natural-number order. -/
theorem stepThree_modelsNat {J : Type*} [LinearOrder J] [Countable J]
    (h : OrderPresentation.ModelsNat J)
    (h37 : ElementarilyEquivalent (BanachBallPower.banachPre (Full J)) concreteY) :
    letI : OrderBot J := OrderPresentation.orderBotOfModelsNat h
    letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat h
    Theory.Models theoryY (BanachBallPower.banachPre (BanachSum J K)) := by
  letI : OrderBot J := OrderPresentation.orderBotOfModelsNat h
  letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat h
  exact stepThree (K := K) J h37

end
end YTheoryNIP.StepThree
