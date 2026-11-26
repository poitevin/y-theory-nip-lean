import YTheoryNIP.OrderPowerRelabel

/-! The full coordinate presentation at the natural-number order. -/

namespace YTheoryNIP.SuccessorInclusion

open ContinuousLogic IntrinsicFormula StepThree HilbertCoordinates
open NormFormula NormFormula.HalfGraph

noncomputable section

theorem fullQ_nat (x : HilbertSpace) : fullQ ℕ x = qSeminorm x := by
  rw [fullQ, CoordinateSeminorm.seminorm_apply, qSeminorm_apply]
  let e : CellGraph.Cell ℕ ≃ OrderedPair :=
    { toFun := fun p => ⟨(p.row, p.col), p.row_lt_col⟩
      invFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.iSup_congr (fun _ => rfl))

/-- The full coordinate model on ℕ carries the concrete norm of the manuscript's Y. -/
def naturalCoordinates : Full ℕ ≃ₗᵢ[ℝ] Y where
  toLinearEquiv := (AugmentedSpace.linearEquiv (fullQ ℕ)).trans Y.linearEquivHilbert.symm
  norm_map' x := by
    change augmentedNorm qSeminorm x.val = augmentedNorm (fullQ ℕ) x.val
    unfold augmentedNorm
    rw [fullQ_nat]

theorem naturalCoordinates_val (x : Full ℕ) : (naturalCoordinates x).toHilbert = x.val := rfl

theorem nat_full_equivalent :
    ElementarilyEquivalent (BanachBallPower.banachPre (Full ℕ)) concreteY :=
  (BanachBallPower.ballElementaryOfEquiv naturalCoordinates).sentenceValue_eq

section OrderComparison

open Filter OmittedColumnPower OrderPowerRelabel

variable {Ω I J : Type*} (U : Ultrafilter Ω)
variable [LinearOrder I] [OrderBot I] [NoMaxOrder I] [Countable I]
variable [LinearOrder J] [OrderBot J] [NoMaxOrder J] [Countable J]

/-- The elementary equivalence conclusion of Lemma 3.7 from a common order power isomorphism. -/
theorem full_equivalent_of_orderPowerIso
    (σ : GermOf U I ≃o GermOf U J) :
    ElementarilyEquivalent (BanachBallPower.banachPre (Full I))
      (BanachBallPower.banachPre (Full J)) :=
  fullEquiv_of_orderPowerIso U σ

theorem full_equivalent_concrete_of_orderPowerIso
    (σ : GermOf U I ≃o GermOf U ℕ) :
    ElementarilyEquivalent (BanachBallPower.banachPre (Full I)) concreteY :=
  fun φ => (full_equivalent_of_orderPowerIso U σ φ).trans (nat_full_equivalent φ)

omit [OrderBot I] [NoMaxOrder I] [OrderBot J] [NoMaxOrder J] in
theorem full_equivalent_modelsNat_of_orderPowerIso (hI : OrderPresentation.ModelsNat I)
    (hJ : OrderPresentation.ModelsNat J) (σ : GermOf U I ≃o GermOf U J) :
    ElementarilyEquivalent (BanachBallPower.banachPre (Full I))
      (BanachBallPower.banachPre (Full J)) := by
  letI : OrderBot I := OrderPresentation.orderBotOfModelsNat hI
  letI : NoMaxOrder I := OrderPresentation.noMaxOfModelsNat hI
  letI : OrderBot J := OrderPresentation.orderBotOfModelsNat hJ
  letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat hJ
  exact full_equivalent_of_orderPowerIso U σ


/-- Step 3 with the order-ultrapower input in place of Banach elementary equivalence. -/
theorem stepThree_of_orderPowerIso {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (σ : GermOf U I ≃o GermOf U ℕ) :
    Theory.Models theoryY (BanachBallPower.banachPre (OmittedColumn.BanachSum I K)) :=
  StepThree.stepThree I (full_equivalent_concrete_of_orderPowerIso U σ)

section InitialChain

open UltrapowerMaps NormFormula.BanachUltrapower ContinuousLogic.Examples StepOne
open scoped NNReal ENNReal Topology

variable [SuccOrder J]

def axis {S : Type*} [LinearOrder S] (i : S ⊕ S) : Full S :=
  ⟨Sum.elim row col i⟩

theorem dense_full_axes :
    Dense (Submodule.span ℝ (Set.range (axis (S := ℕ))) : Set (Full ℕ)) := by
  let E := AugmentedSpace.continuousLinearEquiv (fullQ ℕ) (C := 2) (by norm_num)
    (fun x => by
      letI : Nonempty (CellGraph.Cell ℕ) := ⟨⟨0,1,by decide⟩⟩
      exact CoordinateSeminorm.seminorm_le _ x)
  have h : Dense (Submodule.span ℝ (Set.range (Sum.elim
      (row : ℕ → FullSpace ℕ) col)) : Set (FullSpace ℕ)) := by
    rw [dense_iff_closure_eq]
    exact congrArg (fun s : Submodule ℝ (FullSpace ℕ) => (s : Set (FullSpace ℕ)))
      (span_coordinates ℕ ℕ)
  rw [dense_iff_closure_eq] at h ⊢
  let P := Submodule.span ℝ (Set.range (axis (S := ℕ)))
  have he : E '' (P : Set (Full ℕ)) = Submodule.span ℝ
      (Set.range (Sum.elim (row : ℕ → FullSpace ℕ) col)) := by
    change ((P.map E.toLinearEquiv.toLinearMap : Submodule ℝ (FullSpace ℕ)) : Set (FullSpace ℕ)) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hh : E '' closure (P : Set (Full ℕ)) = Set.univ := by
    change E.toHomeomorph '' closure (P : Set (Full ℕ)) = Set.univ
    rw [E.toHomeomorph.image_closure]
    exact (congrArg closure he).trans h
  exact (Set.image_injective.mpr E.injective) (hh.trans (Set.image_univ.trans E.surjective.range_eq).symm)

private instance : CompleteSpace (Full J) :=
  (completeSpace_congr (e := (fullIso J).toLinearEquiv.toEquiv)
    (fullIso J).toLinearIsometry.isometry.isUniformEmbedding).mp inferInstance

private def initialLift (σ : GermOf U ℕ ≃o GermOf U J) :=
  (fullPowerIso U σ).toLinearIsometry.comp (diagonalIsometry (E := Full ℕ) U)

private theorem chain_nat (n : ℕ) : IntrinsicGeometry.chain (I := ℕ) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.succ (IntrinsicGeometry.chain n) = Nat.succ n
    rw [ih]

private theorem initialLift_axis (σ : GermOf U ℕ ≃o GermOf U J) (i : ℕ ⊕ ℕ) :
    initialLift U σ (axis i) = diagonal U (axis (i.map
      (IntrinsicGeometry.chain (I := J)) (IntrinsicGeometry.chain (I := J)))) := by
  rcases i with n | (n | n)
  · exact fullPowerIso_diagonal_row U σ (by simpa only [chain_nat] using constIndex_chain U σ n)
  · exact fullPowerIso_diagonal_bot_col U σ
  · have hn : 0 < n + 1 := Nat.zero_lt_succ _
    have hJ : ⊥ < IntrinsicGeometry.chain (I := J) (n+1) := IntrinsicGeometry.chain_strictMono hn
    exact fullPowerIso_diagonal_col U σ (i := ⟨n+1,hn⟩)
      (j := ⟨IntrinsicGeometry.chain (I := J) (n+1),hJ⟩)
      (by simpa only [chain_nat] using constIndex_chain U σ (n+1))

private theorem initialLift_mem (σ : GermOf U ℕ ≃o GermOf U J) (x : Full ℕ) :
    initialLift U σ x ∈ (diagonalIsometry (E := Full J) U).range := by
  let d := diagonalIsometry (E := Full J) U
  let T := initialLift U σ
  have hd : IsClosed (d.range : Set (BanachUltrapower U (Full J))) :=
    d.isometry.isClosedEmbedding.isClosed_range
  apply isClosed_property (dense_full_axes.denseRange_val)
    (hd.preimage T.continuous) ?_ x
  intro a
  have h : Submodule.span ℝ (Set.range (axis (S := ℕ))) ≤ d.range.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_, initialLift_axis U σ i |>.symm⟩
  exact h a.property

/-- The specified initial-coordinate map, obtained by restriction to the diagonal. -/
def initialIsometry (σ : GermOf U ℕ ≃o GermOf U J) : Full ℕ →ₗᵢ[ℝ] Full J :=
  (diagonalIsometry (E := Full J) U).equivRange.symm.toLinearIsometry.comp
    { toLinearMap := (initialLift U σ).toLinearMap.codRestrict _ (initialLift_mem U σ)
      norm_map' := (initialLift U σ).norm_map }

theorem initialIsometry_diagonal (σ : GermOf U ℕ ≃o GermOf U J) (x : Full ℕ) :
    diagonal U (initialIsometry U σ x) = fullPowerIso U σ (diagonal U x) := by
  let d := diagonalIsometry (E := Full J) U
  exact congrArg Subtype.val (d.equivRange.apply_symm_apply ⟨_,initialLift_mem U σ x⟩)

theorem initialIsometry_axis (σ : GermOf U ℕ ≃o GermOf U J) (i : ℕ ⊕ ℕ) :
    initialIsometry U σ (axis i) =
      axis (i.map (IntrinsicGeometry.chain (I := J)) (IntrinsicGeometry.chain (I := J))) := by
  apply (diagonalIsometry U).injective
  change diagonal U _ = diagonal U _
  rw [initialIsometry_diagonal]
  exact initialLift_axis U σ i

private theorem ball_diag_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℚ≥0) (x : RationalNormBall E r) :
    (BanachBallPower.diagonalElementary U E r x).val = diagonal U x.val := by
  rw [BanachBallPower.diagonalElementary_val, diagonal]
  exact ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

/-- The specified map along the initial successor chain preserves all rational-ball formulas. -/
theorem initialIsometry_isElementary (σ : GermOf U ℕ ≃o GermOf U J) :
    (BanachBallPower.ballEmbedding (initialIsometry U σ)).IsElementary := by
  let d₁ := BanachBallPower.diagonalElementary U (Full ℕ)
  let d₂ := BanachBallPower.diagonalElementary U (Full J)
  let e := BanachBallPower.ballElementaryOfEquiv (fullPowerIso U σ)
  let f := BanachBallPower.ballEmbedding (initialIsometry U σ)
  intro n Γ φ a
  have h (i : Fin n) : e (Γ i) (d₁ (Γ i) (a i)) = d₂ (Γ i) (f (Γ i) (a i)) := by
    apply Subtype.ext
    change fullPowerIso U σ ((d₁ (Γ i) (a i)).val) = (d₂ (Γ i) (f (Γ i) (a i))).val
    rw [ball_diag_val, ball_diag_val]
    exact (initialIsometry_diagonal U σ (a i).val).symm
  have he := (e.comp d₁).map_formula φ a
  have hf := d₂.map_formula φ (f.mapAssignment a)
  change φ.realize (BanachBallPower.banachPre (Full ℕ)) a =
    φ.realize (BanachBallPower.analyticPowerPre U (Full J))
      (fun i => e (Γ i) (d₁ (Γ i) (a i))) at he
  change φ.realize (BanachBallPower.banachPre (Full J)) (f.mapAssignment a) =
    φ.realize (BanachBallPower.analyticPowerPre U (Full J))
      (fun i => d₂ (Γ i) (f (Γ i) (a i))) at hf
  rw [funext h] at he
  exact he.trans hf.symm

/-- The real-linear isometry from concrete Y to the initial coordinates of the target. -/
def concreteInitialLinear (σ : GermOf U ℕ ≃o GermOf U J) : Y →ₗᵢ[ℝ] Full J :=
  (initialIsometry U σ).comp naturalCoordinates.symm.toLinearIsometry

theorem unit_eq_basisVector (n : ℕ) : unit n = basisVector n := by
  apply lp.ext
  funext i
  rw [unit_apply, basisVector_apply]

theorem concreteInitialLinear_row (σ : GermOf U ℕ ≃o GermOf U J) (n : ℕ) :
    concreteInitialLinear U σ (xInY n) = axis (.inl (IntrinsicGeometry.chain (I := J) n)) := by
  have h : naturalCoordinates (axis (.inl n)) = xInY n := by
    apply Y.ext
    change WithLp.toLp 2 (unit n, 0) = WithLp.toLp 2 (basisVector n, 0)
    rw [unit_eq_basisVector]
  change initialIsometry U σ (naturalCoordinates.symm (xInY n)) = _
  rw [← h, LinearIsometryEquiv.symm_apply_apply]
  exact initialIsometry_axis U σ (.inl n)

theorem concreteInitialLinear_col (σ : GermOf U ℕ ≃o GermOf U J) (n : ℕ) :
    concreteInitialLinear U σ (yInY n) = axis (.inr (IntrinsicGeometry.chain (I := J) n)) := by
  have h : naturalCoordinates (axis (.inr n)) = yInY n := by
    apply Y.ext
    change WithLp.toLp 2 (0, unit n) = WithLp.toLp 2 (0, basisVector n)
    rw [unit_eq_basisVector]
  change initialIsometry U σ (naturalCoordinates.symm (yInY n)) = _
  rw [← h, LinearIsometryEquiv.symm_apply_apply]
  exact initialIsometry_axis U σ (.inr n)

/-- The initial inclusion from the existing concrete Y presentation. -/
def concreteInitial (σ : GermOf U ℕ ≃o GermOf U J) :
    ElementaryEmbedding concreteY (BanachBallPower.banachPre (Full J)) :=
  ({ toEmbedding := BanachBallPower.ballEmbedding (initialIsometry U σ)
     map_formula := initialIsometry_isElementary U σ } :
    ElementaryEmbedding (BanachBallPower.banachPre (Full ℕ)) (BanachBallPower.banachPre (Full J))).comp
    (BanachBallPower.ballElementaryOfEquiv naturalCoordinates.symm)

theorem concreteInitial_val (σ : GermOf U ℕ ≃o GermOf U J)
    (r : ℚ≥0) (x : RationalNormBall Y r) :
    (concreteInitial U σ r x).val = concreteInitialLinear U σ x.val := rfl

omit [OrderBot J] [NoMaxOrder J] [SuccOrder J] in
def concreteInitial_modelsNat_of_orderPowerIso (h : OrderPresentation.ModelsNat J)
    (σ : GermOf U ℕ ≃o GermOf U J) :
    ElementaryEmbedding concreteY (BanachBallPower.banachPre (Full J)) := by
  letI : OrderBot J := OrderPresentation.orderBotOfModelsNat h
  letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat h
  letI : SuccOrder J := OrderPresentation.succOrderOfModelsNat h
  exact concreteInitial U σ

end InitialChain

omit [OrderBot I] [NoMaxOrder I] in
/-- Step 3 for a countable model of the order theory, conditional on the classical comparison. -/
theorem stepThree_modelsNat_of_orderPowerIso {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (h : OrderPresentation.ModelsNat I)
    (σ : GermOf U I ≃o GermOf U ℕ) :
    letI : OrderBot I := OrderPresentation.orderBotOfModelsNat h
    letI : NoMaxOrder I := OrderPresentation.noMaxOfModelsNat h
    Theory.Models theoryY (BanachBallPower.banachPre (OmittedColumn.BanachSum I K)) := by
  letI : OrderBot I := OrderPresentation.orderBotOfModelsNat h
  letI : NoMaxOrder I := OrderPresentation.noMaxOfModelsNat h
  exact stepThree_of_orderPowerIso U σ

end OrderComparison

end
end YTheoryNIP.SuccessorInclusion
