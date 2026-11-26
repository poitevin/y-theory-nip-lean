import YTheoryNIP.Lemma37

/-! The initial-coordinate map, with the same back-and-forth used for its elementarity. -/

namespace YTheoryNIP.InitialCoordinateEmbedding

open NormFormula NormFormula.HalfGraph NormFormula.BanachUltrapower
open Filter OmittedColumnPower CoordinatePositions CoordinatePowerRelabel OrderPowerRelabel
open OrderPowerTypes FinitePowerCoordinates PowerBackAndForth UltrapowerMaps
open HilbertCoordinates StepThree SuccessorInclusion ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal ENNReal Topology

noncomputable section

set_option maxHeartbeats 400000

variable {J : Type*} [LinearOrder J] [OrderBot J] [NoMaxOrder J] [Countable J] [SuccOrder J]

local notation "c" => IntrinsicGeometry.chain (I := J)
local notation "Cols" => OmittedColumn.Columns

/-- The prefix of the standard chain can be matched in the countable back-and-forth. -/
theorem exists_chain_position (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hJ : OrderPresentation.ModelsNat J) (n : ℕ) :
    ∃ p : Position (I := ℕ) (J := J) U, ∀ k < n,
      constIndex U k ∈ Set.range p.left ∧ p.labels (constIndex U k) = constIndex U (c k) := by
  induction n with
  | zero => exact ⟨Lemma37.emptyPosition U Lemma37.nat_models hJ, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨p,hp,hn⟩ := s.extendLeft hU (constIndex U n)
    have hold (k : ℕ) (hk : k < n) :
        constIndex U k ∈ Set.range p.left ∧ p.labels (constIndex U k) = constIndex U (c k) :=
      ⟨hp.1 (hs k hk).1, (hp.2 (hs k hk).1).symm.trans (hs k hk).2⟩
    have hnew : p.labels (constIndex U n) = constIndex U (c n) := by
      cases n with
      | zero => exact p.bot_eq
      | succ m =>
        obtain ⟨i,hi⟩ := (hold m (Nat.lt_succ_self m)).1
        obtain ⟨j,hj⟩ := hn
        have hcov : constIndex U m ⋖ constIndex U (m+1) :=
          constIndex_covBy U (Order.covBy_succ m)
        have ht := (p.same.covBy_iff i j).mp (by rwa [hi,hj])
        simp only [Function.comp_apply, hi, hj, (hold m (Nat.lt_succ_self m)).2] at ht
        have hx : constIndex U (c m) ⋖ constIndex U (c (m+1)) :=
          constIndex_covBy U (Order.covBy_succ (c m))
        exact le_antisymm (le_of_not_gt fun h => ht.2 hx.lt h)
          (le_of_not_gt fun h => hx.2 ht.lt h)
    refine ⟨p, fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact hold k hlt
    · exact ⟨hn,hnew⟩

private def chainEmbedding : ℕ ↪ J := ⟨c, IntrinsicGeometry.chain_strictMono.injective⟩

private def hilbertMap : FullSpace ℕ →ₗᵢ[ℝ] FullSpace J :=
  (includeL2 (chainEmbedding (J := J))).withLpProdMap 2 (includeL2 chainEmbedding)

theorem includeL2_unit {A B : Type*} (f : A ↪ B) (i : A) :
    includeL2 f (unit i) = unit (f i) := by
  classical
  rw [includeL2, synthesize, unit, OrthogonalFamily.linearIsometry_apply_single]
  rw [LinearIsometry.toSpanSingleton_apply]
  simp only [Function.comp_apply, one_smul]

/-- The canonical real-linear map on the full coordinate carriers. -/
def linearMap : Full ℕ →ₗ[ℝ] Full J :=
  (AugmentedSpace.linearEquiv (fullQ J)).symm.toLinearMap.comp
    ((hilbertMap (J := J)).toLinearMap.comp (AugmentedSpace.linearEquiv (fullQ ℕ)).toLinearMap)

omit [Countable J] in
/-- The initial-chain map preserves the coefficient at the least column. -/
theorem linearMap_leastColumn (x : Full ℕ) :
    (linearMap (J := J) x).val.snd (⊥ : J) = x.val.snd 0 := by
  change includeL2 (chainEmbedding (J := J)) x.val.snd (⊥ : J) = _
  have hu : includeL2 (chainEmbedding (J := J)) (unit 0) = unit (⊥ : J) :=
    includeL2_unit chainEmbedding 0
  rw [← inner_unit, ← hu, LinearIsometry.inner_map_map, inner_unit]

omit [Countable J] in
theorem linearMap_axis (i : ℕ ⊕ ℕ) :
    linearMap (J := J) (axis i) = axis (i.map c c) := by
  apply (AugmentedSpace.linearEquiv (fullQ J)).injective
  rcases i with i | i
  · change WithLp.toLp 2 (includeL2 chainEmbedding (unit i), includeL2 chainEmbedding 0) =
      WithLp.toLp 2 (unit (c i), 0)
    rw [includeL2_unit, map_zero]
    rfl
  · change WithLp.toLp 2 (includeL2 chainEmbedding 0, includeL2 chainEmbedding (unit i)) =
      WithLp.toLp 2 (0, unit (c i))
    rw [includeL2_unit, map_zero]
    rfl

private def axisIndex : ℕ ⊕ ℕ → ℕ := Sum.elim id id

private def prefixSpan (n : ℕ) : Submodule ℝ (Full ℕ) :=
  Submodule.span ℝ (axis '' {i | axisIndex i < n})

private theorem prefixSpan_mono {m n : ℕ} (h : m ≤ n) : prefixSpan m ≤ prefixSpan n := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,lt_of_lt_of_le hi h,rfl⟩

private abbrev algebraic := Submodule.span ℝ (Set.range (axis (S := ℕ)))

private theorem exists_prefix (x : Full ℕ) (h : x ∈ algebraic) : ∃ n, x ∈ prefixSpan n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    exact ⟨axisIndex i+1, Submodule.subset_span ⟨i,Nat.lt_succ_self _,rfl⟩⟩
  · exact ⟨0,(prefixSpan 0).zero_mem⟩
  · rintro x y _ _ ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,(prefixSpan _).add_mem (prefixSpan_mono (le_max_left m n) hm)
      (prefixSpan_mono (le_max_right m n) hn)⟩
  · rintro r x _ ⟨n,hn⟩
    exact ⟨n,(prefixSpan n).smul_mem r hn⟩

variable (U : Ultrafilter ℕ)

private abbrev Pos := Position (I := ℕ) (J := J) U

private def leftDiag : Full ℕ →ₗᵢ[ℝ] Carrier ℝ U ℕ :=
  (diagonalIsometry U).comp (fullIso ℕ).symm.toLinearIsometry

private def rightDiag : Full J →ₗᵢ[ℝ] Carrier ℝ U J :=
  (diagonalIsometry U).comp (fullIso J).symm.toLinearIsometry

private theorem constant_row {S : Type*} [LinearOrder S] [OrderBot S] (i : S) :
    diagonal U (row (J := Cols S) i) = indexedFamily U (.inl (constIndex U i)) := by
  exact diagonal_eq_germVector U row
    (fun k => ((coordinates_orthonormal S (Cols S)).norm_eq_one (.inl k)).le) i

private theorem constant_col {S : Type*} [LinearOrder S] [OrderBot S] (j : Cols S) :
    diagonal U (col (I := S) j) = indexedFamily U (.inr (constIndex U j)) := by
  exact diagonal_eq_germVector U col
    (fun k => ((coordinates_orthonormal S (Cols S)).norm_eq_one (.inr k)).le) j

private theorem position_axis {n : ℕ} (p : Pos U)
    (hp : ∀ k < n, constIndex U k ∈ Set.range p.left ∧
      p.labels (constIndex U k) = constIndex U (c k))
    (i : ℕ ⊕ ℕ) (hi : axisIndex i < n) :
    leftDiag U (axis i) ∈ subspace ℝ U ℕ (Set.range p.left) ∧
    relabel ℝ U (Lemma37.invisibleIso U) p (leftDiag U (axis i)) =
      rightDiag U (linearMap (axis i)) := by
  rw [linearMap_axis]
  rcases i with k | (k | k)
  · have h := hp k hi
    change diagonal U ((fullIso ℕ).symm ⟨row k⟩) ∈ _ ∧
      relabel ℝ U (Lemma37.invisibleIso U) p (diagonal U ((fullIso ℕ).symm ⟨row k⟩)) =
        diagonal U ((fullIso J).symm ⟨row (c k)⟩)
    rw [← fullIso_row ℕ k, ← fullIso_row J (c k)]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    refine ⟨diagonal_mem_subspace ℝ U _ _ _ ?_, relabel_diagonal ℝ U _ p _ _ _ ?_⟩
    · rw [constant_row]
      exact supported_axis U _ _ h.1
    · rw [constant_row, constant_row]
      unfold transport
      rw [hilbertRelabel_axis]
      exact congrArg (fun j => indexedFamily U (.inl j)) h.2
  · change diagonal U ((fullIso ℕ).symm ⟨col (⊥ : ℕ)⟩) ∈ _ ∧
      relabel ℝ U (Lemma37.invisibleIso U) p (diagonal U ((fullIso ℕ).symm ⟨col (⊥ : ℕ)⟩)) =
        diagonal U ((fullIso J).symm ⟨col (⊥ : J)⟩)
    rw [← fullIso_bot_col ℕ, ← fullIso_bot_col J]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    refine ⟨diagonal_mem_subspace ℝ U _ _ _ ?_, relabel_diagonal ℝ U _ p _ _ _ ?_⟩
    · rw [show diagonal U (0 : OmittedColumn.Space ℕ) = 0 from (diagonalIsometry U).map_zero]
      exact (supported U _).zero_mem
    · rw [show diagonal U (0 : OmittedColumn.Space ℕ) = 0 from (diagonalIsometry U).map_zero,
        map_zero, show diagonal U (0 : OmittedColumn.Space J) = 0 from (diagonalIsometry U).map_zero]
  · let i : Cols ℕ := ⟨k+1,Nat.zero_lt_succ _⟩
    let j : Cols J := ⟨c (k+1),IntrinsicGeometry.chain_strictMono (Nat.zero_lt_succ k)⟩
    have h := hp (k+1) hi
    change diagonal U ((fullIso ℕ).symm ⟨col i.val⟩) ∈ _ ∧
      relabel ℝ U (Lemma37.invisibleIso U) p (diagonal U ((fullIso ℕ).symm ⟨col i.val⟩)) =
        diagonal U ((fullIso J).symm ⟨col j.val⟩)
    rw [← fullIso_col ℕ i, ← fullIso_col J j]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    refine ⟨diagonal_mem_subspace ℝ U _ _ _ ?_, relabel_diagonal ℝ U _ p _ _ _ ?_⟩
    · rw [constant_col]
      exact supported_axis U _ _ h.1
    · rw [constant_col, constant_col]
      unfold transport
      rw [hilbertRelabel_axis]
      have he : axesEquiv U p.labels p.bot_eq (.inr (constIndex U i)) = .inr (constIndex U j) :=
        axis_of_label U p.labels p.bot_eq (.inr (constIndex U i)) (.inr (constIndex U j)) rfl h.2
      rw [he]

private theorem position_prefix {n : ℕ} (p : Pos U)
    (hp : ∀ k < n, constIndex U k ∈ Set.range p.left ∧
      p.labels (constIndex U k) = constIndex U (c k))
    {x : Full ℕ} (hx : x ∈ prefixSpan n) :
    leftDiag U x ∈ subspace ℝ U ℕ (Set.range p.left) ∧
    relabel ℝ U (Lemma37.invisibleIso U) p (leftDiag U x) = rightDiag U (linearMap x) := by
  let L : Full ℕ →ₗ[ℝ] Carrier ℝ U J :=
    (relabel ℝ U (Lemma37.invisibleIso U) p).toLinearMap.comp (leftDiag U).toLinearMap
  let R : Full ℕ →ₗ[ℝ] Carrier ℝ U J :=
    (rightDiag (J := J) U).toLinearMap.comp (linearMap (J := J))
  have h : prefixSpan n ≤ (subspace ℝ U ℕ (Set.range p.left)).comap (leftDiag U).toLinearMap ⊓
      (L-R).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨h₁,h₂⟩ := position_axis U p hp i hi
    exact ⟨h₁, sub_eq_zero.mpr h₂⟩
  exact ⟨(h hx).1,sub_eq_zero.mp (h hx).2⟩

private def fullToHilbert (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    Full S ≃L[ℝ] FullSpace S := by
  letI : Nonempty (CellGraph.Cell S) := by
    obtain ⟨j,hj⟩ := exists_gt (⊥ : S)
    exact ⟨⟨⊥,j,hj⟩⟩
  exact AugmentedSpace.continuousLinearEquiv (fullQ S) (C := 2) (by norm_num)
    (CoordinateSeminorm.seminorm_le _)

omit [Countable J] in
private theorem linearMap_continuous : Continuous (linearMap (J := J)) := by
  exact (fullToHilbert J).symm.continuous.comp
    ((hilbertMap (J := J)).continuous.comp (fullToHilbert ℕ).continuous)

theorem linearMap_norm (hJ : OrderPresentation.ModelsNat J) (x : Full ℕ) :
    ‖linearMap (J := J) x‖ = ‖x‖ := by
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  apply isClosed_property dense_full_axes.denseRange_val
    (isClosed_eq (linearMap_continuous (J := J)).norm continuous_norm) ?_ x
  intro a
  obtain ⟨n,hn⟩ := exists_prefix a.val a.property
  obtain ⟨p,hp⟩ := exists_chain_position U hU hJ n
  obtain ⟨hmem,heq⟩ := position_prefix U p hp hn
  change ‖linearMap (J := J) a.val‖ = ‖a.val‖
  rw [← (rightDiag (J := J) U).norm_map (linearMap (J := J) a.val), ← heq,
    relabel_norm ℝ U (Lemma37.invisibleIso U) hU p hmem, (leftDiag U).norm_map]

def isometry (hJ : OrderPresentation.ModelsNat J) : Full ℕ →ₗᵢ[ℝ] Full J where
  toLinearMap := linearMap
  norm_map' := linearMap_norm hJ

private def diagElementary (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    ElementaryEmbedding (BanachBallPower.banachPre (Full S))
      (BanachBallPower.analyticPowerPre U (OmittedColumn.BanachSum S ℝ)) :=
  (BanachBallPower.diagonalElementary U (OmittedColumn.BanachSum S ℝ)).comp
    (BanachBallPower.ballElementaryOfEquiv (fullIso S).symm)

private theorem diagElementary_val {S : Type*} [LinearOrder S] [OrderBot S] [NoMaxOrder S]
    (r : ℚ≥0) (x : RationalNormBall (Full S) r) :
    (diagElementary U S r x).val = diagonal U ((fullIso S).symm x.val) := by
  change (BanachBallPower.diagonalElementary U (OmittedColumn.BanachSum S ℝ) r
    ((BanachBallPower.ballElementaryOfEquiv (fullIso S).symm) r x)).val = _
  rw [BanachBallPower.diagonalElementary_val, diagonal]
  exact StepOne.ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl)

/-- Elementarity of the particular canonical map along the initial successor chain. -/
theorem isElementary (hJ : OrderPresentation.ModelsNat J) :
    (BanachBallPower.ballEmbedding (isometry hJ)).IsElementary := by
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  let d := Lemma37.invisibleIso (I := ℕ) (J := J) U
  let f := BanachBallPower.ballEmbedding (isometry hJ)
  let incl := BanachBallPower.ballEmbedding algebraic.subtypeₗᵢ
  let E := diagElementary U ℕ
  let F := diagElementary U J
  intro n Γ φ a
  have hd : DenseRange (incl.mapAssignment (Γ := Γ)) :=
    DenseRange.piMap fun k => denseRange_rationalNormBallMap _ dense_full_axes.denseRange_val (Γ k)
  change φ.realize _ a = φ.realize _ (f.mapAssignment a)
  apply isClosed_property hd
    (isClosed_eq (φ.realize_uniformContinuous _).continuous
      ((φ.realize_uniformContinuous _).continuous.comp f.mapAssignment_continuous)) ?_ a
  intro b
  let a' := incl.mapAssignment b
  have hr (k : Fin n) : ∃ m, (a' k).val ∈ prefixSpan m :=
    exists_prefix (b k).val.val (b k).val.property
  choose m hm using hr
  let N := Finset.univ.sup m
  obtain ⟨p,hp⟩ := exists_chain_position U hU hJ N
  have hpos (k : Fin n) :=
    position_prefix U p hp (prefixSpan_mono (Finset.le_sup (f := m) (Finset.mem_univ k)) (hm k))
  have hmatch : Alignment.Matched (positions ℝ U d hU) (E.mapAssignment a')
      (F.mapAssignment (f.mapAssignment a')) := by
    let P := ballPosition ℝ U d hU p
    let args : P.P.Assignment Γ := fun k =>
      ⟨⟨leftDiag U (a' k).val,(hpos k).1⟩,
        ((leftDiag U).norm_map (a' k).val).trans_le (a' k).property⟩
    refine ⟨P,⟨p,rfl⟩,args,?_,?_⟩
    · funext k
      apply Subtype.ext
      exact diagElementary_val U (Γ k) (a' k)
    · funext k
      apply Subtype.ext
      change (F (Γ k) (f (Γ k) (a' k))).val =
        relabel ℝ U d p (leftDiag U (a' k).val)
      rw [show (F (Γ k) (f (Γ k) (a' k))).val =
        diagonal U ((fullIso J).symm (f (Γ k) (a' k)).val) from
          diagElementary_val U (Γ k) (f (Γ k) (a' k))]
      exact (hpos k).2.symm
  exact (E.map_formula φ a').trans
    ((Alignment.realizes_eq (positions ℝ U d hU) (positions_forth ℝ U d hU) (positions_back ℝ U d hU) φ _ _ hmatch).trans
      (F.map_formula φ (f.mapAssignment a')).symm)

def concreteLinear (hJ : OrderPresentation.ModelsNat J) : Y →ₗᵢ[ℝ] Full J :=
  (isometry hJ).comp naturalCoordinates.symm.toLinearIsometry

theorem concreteLinear_row (hJ : OrderPresentation.ModelsNat J) (n : ℕ) :
    concreteLinear hJ (xInY n) = axis (.inl (c n)) := by
  have h : naturalCoordinates (axis (.inl n)) = xInY n := by
    apply Y.ext
    change WithLp.toLp 2 (unit n, 0) = WithLp.toLp 2 (basisVector n, 0)
    rw [unit_eq_basisVector]
  change linearMap (naturalCoordinates.symm (xInY n)) = _
  rw [← h, LinearIsometryEquiv.symm_apply_apply]
  exact linearMap_axis (.inl n)

theorem concreteLinear_col (hJ : OrderPresentation.ModelsNat J) (n : ℕ) :
    concreteLinear hJ (yInY n) = axis (.inr (c n)) := by
  have h : naturalCoordinates (axis (.inr n)) = yInY n := by
    apply Y.ext
    change WithLp.toLp 2 (0, unit n) = WithLp.toLp 2 (0, basisVector n)
    rw [unit_eq_basisVector]
  change linearMap (naturalCoordinates.symm (yInY n)) = _
  rw [← h, LinearIsometryEquiv.symm_apply_apply]
  exact linearMap_axis (.inr n)

def concreteElementary (hJ : OrderPresentation.ModelsNat J) :
    ElementaryEmbedding concreteY (BanachBallPower.banachPre (Full J)) :=
  ({ toEmbedding := BanachBallPower.ballEmbedding (isometry hJ)
     map_formula := isElementary hJ } :
    ElementaryEmbedding (BanachBallPower.banachPre (Full ℕ)) (BanachBallPower.banachPre (Full J))).comp
    (BanachBallPower.ballElementaryOfEquiv naturalCoordinates.symm)

theorem concreteElementary_val (hJ : OrderPresentation.ModelsNat J) (r : ℚ≥0)
    (x : RationalNormBall Y r) :
    (concreteElementary hJ r x).val = concreteLinear hJ x.val := rfl

omit [OrderBot J] [NoMaxOrder J] [SuccOrder J] in
/-- Lemma 3.7, the elementary inclusion along the initial successor chain. -/
def concreteElementary_modelsNat (hJ : OrderPresentation.ModelsNat J) :
    ElementaryEmbedding concreteY (BanachBallPower.banachPre (Full J)) := by
  letI : OrderBot J := OrderPresentation.orderBotOfModelsNat hJ
  letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat hJ
  letI : SuccOrder J := OrderPresentation.succOrderOfModelsNat hJ
  exact concreteElementary hJ

end
end YTheoryNIP.InitialCoordinateEmbedding
