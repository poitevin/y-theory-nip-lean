import YTheoryNIP.IsometryInvariants
import YTheoryNIP.StepFourEdges
import YTheoryNIP.Lemma37

/-! Step 4 of Theorem 3.9: the isometry criterion. -/

namespace YTheoryNIP.StepFour

open FirstOrder ContinuousLogic IntrinsicFormula CellGraph OrderRelativization
open HilbertCoordinates OmittedColumn Filter
open scoped FirstOrder ENNReal NNReal

noncomputable section

section Orders

variable {I : Type*} [LinearOrder I]

theorem exists_predecessor (hI : OrderPresentation.ModelsNat I) {a b : I} (h : b < a) :
    ∃ c : I, c ⋖ a :=
  OrderPresentation.exists_predecessor hI h

variable [OrderBot I] [NoMaxOrder I] [SuccOrder I]

/-- The successor map identifies the index order with the columns above its least point. -/
def successorColumnsIso (hI : OrderPresentation.ModelsNat I) : I ≃o Columns I := by
  let f (i : I) : Columns I := ⟨Order.succ i, bot_lt_of_lt (Order.lt_succ i)⟩
  have hm : StrictMono f := fun _ b hab => (Order.succ_le_of_lt hab).trans_lt (Order.lt_succ b)
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨c, hc⟩ := exists_predecessor hI j.property
    exact ⟨c, Subtype.ext (Order.succ_eq_of_covBy hc)⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hs⟩
          map_rel_iff' := hm.le_iff_le }

end Orders

section Concrete

variable (I K : Type*) [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The interpreted first-row order recovers the original indexing order. -/
def sumOrderIso (hI : OrderPresentation.ModelsNat I)
    (hM : Theory.Models theoryY (banachModel (BanachSum I K))) :
    letI := OrderPresentation.structureOfOrder I
    I ≃[orderLanguage] InterpretedOrder (sumModel I K hM) := by
  letI := OrderPresentation.structureOfOrder I
  let r := StepOne.firstRowOrderIso (I := I)
  let s := successorColumnsIso hI
  let f : I ≃[orderLanguage] Row (Cell I) :=
    { toEquiv := s.toEquiv.trans r.toEquiv.symm
      map_fun' g := nomatch g
      map_rel' := by
        intro n p a
        cases p
        change Language.Structure.RelMap (L := orderLanguage) Relation.parallel
          ![r.symm (s (a 0)), r.symm (s (a 1))] ↔ a 0 < a 1
        exact r.symm.map_rel_iff.trans s.lt_iff_lt }
  exact (rowIso (sumGraphIso I K hM)).comp f

/-- The manuscript's coordinate seminorm has trivial kernel on the omitted-column space. -/
theorem coordinate_q_zero_iff (x : Space I) : q I x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hp (i : I) (j : Columns I) (hij : i < j.val) : x.fst i + x.snd j = 0 :=
      abs_eq_zero.mp (le_antisymm
        ((abs_coordinate_le_q I ⟨i, j.val, hij⟩ x).trans_eq hx) (abs_nonneg _))
    have heq (i k : I) : x.fst i = x.fst k := by
      obtain ⟨j, hj⟩ := exists_gt (max i k)
      let c : Columns I := ⟨j, bot_lt_of_lt hj⟩
      linarith [hp i c ((le_max_left i k).trans_lt hj), hp k c ((le_max_right i k).trans_lt hj)]
    have ht := IntrinsicGeometry.tendsto_coordinate_zero x.fst
      (IntrinsicGeometry.chain_strictMono (I := I)).injective
    simp_rw [heq (IntrinsicGeometry.chain _) ⊥] at ht
    have hb : x.fst ⊥ = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · exact (heq i ⊥).trans hb
    · simpa only [hb, zero_add] using hp ⊥ i i.property
  · rintro rfl
    exact map_zero _

omit [CompleteSpace K] in
/-- A concrete sum vector lies in the intrinsic kernel exactly when its visible coordinates vanish. -/
theorem recover_q_zero_iff
    (hM : Theory.Models theoryY (banachModel (BanachSum I K))) (x : BanachSum I K) :
    recover .seminorm x = 0 ↔ x.val.fst = 0 := by
  rw [recover_q_sum I K hM, coordinate_q_zero_iff I]

end Concrete

section Dimension

variable (I K : Type) [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The intrinsic kernel of the concrete sum is its Hilbert summand, with the Hilbert norm. -/
def summandKernelIso (hM : Theory.Models theoryY (banachModel (BanachSum I K))) :
    K ≃ₗᵢ[ℝ] kernel hM := by
  let f (k : K) : kernel hM :=
    ⟨⟨⟨WithLp.toLp 2 (0, k)⟩⟩, (recover_q_zero_iff I K hM _).mpr rfl⟩
  apply LinearIsometryEquiv.ofSurjective
    { toFun := f
      map_add' := by
        intro x y
        apply Subtype.ext
        apply (HilbertCarrier.continuousLinearEquiv (hE := hM)).injective
        apply (NormFormula.AugmentedSpace.linearEquiv (sumQ I K)).injective
        apply WithLp.ofLp_injective 2
        exact Prod.ext (zero_add (0 : Space I)).symm rfl
      map_smul' := by
        intro r x
        apply Subtype.ext
        apply (HilbertCarrier.continuousLinearEquiv (hE := hM)).injective
        apply (NormFormula.AugmentedSpace.linearEquiv (sumQ I K)).injective
        apply WithLp.ofLp_injective 2
        exact Prod.ext (smul_zero r : r • (0 : Space I) = 0).symm rfl
      norm_map' := by
        intro k
        change recover .hilbert (f k).val.val = ‖k‖
        rw [recover_h_sum I K hM]
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg k)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [f] }
  intro x
  refine ⟨x.val.val.val.snd, Subtype.ext ?_⟩
  apply (HilbertCarrier.continuousLinearEquiv (hE := hM)).injective
  apply (NormFormula.AugmentedSpace.linearEquiv (sumQ I K)).injective
  apply WithLp.ofLp_injective 2
  exact Prod.ext ((recover_q_zero_iff I K hM _).mp x.property).symm rfl

theorem summand_dimension [TopologicalSpace.SeparableSpace K]
    (hM : Theory.Models theoryY (banachModel (BanachSum I K))) :
    HilbertDimension.dimension K = kernelDimension hM :=
  @HilbertDimension.dimension_eq_of_iso K _ _ _ (kernel hM) _ _ (kernelComplete hM) _
    (summandKernelIso I K hM)

end Dimension

section Relabel

variable {I J K K' : Type*} [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K']

private def relabelCells (e : I ≃o J) : Cell I ≃ Cell J where
  toFun p := ⟨e p.row, e p.col, e.strictMono p.row_lt_col⟩
  invFun p := ⟨e.symm p.row, e.symm p.col, e.symm.strictMono p.row_lt_col⟩
  left_inv _ := Cell.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv _ := Cell.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

/-- Relabeling the coordinate orders and applying a Hilbert isometry preserves the augmented norm. -/
def relabelSum (e : I ≃o J) (g : K ≃ₗᵢ[ℝ] K') : BanachSum I K ≃ₗᵢ[ℝ] BanachSum J K' := by
  let c := OrderPowerRelabel.columnsEquiv e.toEquiv e.map_bot
  let r := (reindexL2 e.toEquiv).withLpProdCongr 2 (reindexL2 c)
  refine StepThree.renorm (sumQ I K) (sumQ J K') (r.withLpProdCongr 2 g) (fun x => ?_)
  change q J (r x.fst) = q I x.fst
  rw [q_apply, q_apply]
  symm
  apply (relabelCells e).iSup_congr
  intro p
  symm
  have hc : c (pairIndices I p).2 = (pairIndices J (relabelCells e p)).2 := Subtype.ext rfl
  change |x.fst.fst p.row + x.fst.snd (pairIndices I p).2| =
    |reindexL2 e.toEquiv x.fst.fst (e p.row) +
      reindexL2 c x.fst.snd (pairIndices J (relabelCells e p)).2|
  rw [← hc]
  exact congrArg abs (congrArg₂ (· + ·)
    (reindexL2_apply e.toEquiv x.fst.fst p.row)
    (reindexL2_apply c x.fst.snd (pairIndices I p).2)).symm

end Relabel

section Criterion

variable {I J K K' : Type} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I] [Countable I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J] [SuccOrder J] [Countable J]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K']

variable [TopologicalSpace.SeparableSpace K] [TopologicalSpace.SeparableSpace K']

private def orderIsoOfLanguageIso
    (a : @Language.Equiv orderLanguage I J (OrderPresentation.structureOfOrder I)
      (OrderPresentation.structureOfOrder J)) : I ≃o J := by
  letI := OrderPresentation.structureOfOrder I
  letI := OrderPresentation.structureOfOrder J
  refine { toEquiv := a.toEquiv, map_rel_iff' := fun {i j} => ?_ }
  have hlt (i j : I) : a i < a j ↔ i < j := a.map_rel Relation.parallel ![i, j]
  exact ⟨fun h => le_of_not_gt (fun hn => (not_lt_of_ge h) ((hlt j i).mpr hn)),
    fun h => le_of_not_gt (fun hn => (not_lt_of_ge h) ((hlt j i).mp hn))⟩

theorem invariants_of_isometry (hI : OrderPresentation.ModelsNat I)
    (hJ : OrderPresentation.ModelsNat J) (e : BanachSum I K ≃ₗᵢ[ℝ] BanachSum J K') :
    Nonempty (I ≃o J) ∧ HilbertDimension.dimension K = HilbertDimension.dimension K' := by
  let hM : Theory.Models theoryY (banachModel (BanachSum I K)) := Lemma37.stepThree hI
  let hN : Theory.Models theoryY (banachModel (BanachSum J K')) := Lemma37.stepThree hJ
  letI := OrderPresentation.structureOfOrder I
  letI := OrderPresentation.structureOfOrder J
  let a := ((sumOrderIso J K' hJ hN).symm.comp (interpretedOrderIso hM hN e)).comp
    (sumOrderIso I K hI hM)
  constructor
  · exact ⟨orderIsoOfLanguageIso a⟩
  · exact HilbertDimension.dimension_eq_of_iso
      (((summandKernelIso I K hM).trans (kernelIso hM hN e)).trans
        (summandKernelIso J K' hN).symm)

theorem isometry_iff (hI : OrderPresentation.ModelsNat I) (hJ : OrderPresentation.ModelsNat J) :
    Nonempty (BanachSum I K ≃ₗᵢ[ℝ] BanachSum J K') ↔
      Nonempty (I ≃o J) ∧ HilbertDimension.dimension K = HilbertDimension.dimension K' := by
  constructor
  · rintro ⟨e⟩
    exact invariants_of_isometry hI hJ e
  · rintro ⟨⟨e⟩, hd⟩
    obtain ⟨g⟩ := HilbertDimension.nonempty_iso_iff.mpr hd
    exact ⟨relabelSum e g⟩

/-- The same criterion expressed entirely in terms of the intrinsic invariants
of the two concrete models. -/
theorem intrinsic_isometry_iff (hI : OrderPresentation.ModelsNat I)
    (hJ : OrderPresentation.ModelsNat J)
    (hM : Theory.Models theoryY (banachModel (BanachSum I K)))
    (hN : Theory.Models theoryY (banachModel (BanachSum J K'))) :
    Nonempty (BanachSum I K ≃ₗᵢ[ℝ] BanachSum J K') ↔
      Nonempty (InterpretedOrder (sumModel I K hM) ≃[orderLanguage]
        InterpretedOrder (sumModel J K' hN)) ∧
      kernelDimension hM = kernelDimension hN := by
  have hdM := summand_dimension I K hM
  have hdN := summand_dimension J K' hN
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨interpretedOrderIso hM hN e⟩,
      hdM.symm.trans ((invariants_of_isometry hI hJ e).2.trans hdN)⟩
  · rintro ⟨⟨e⟩, hd⟩
    letI := OrderPresentation.structureOfOrder I
    letI := OrderPresentation.structureOfOrder J
    let a := ((sumOrderIso J K' hJ hN).symm.comp e).comp (sumOrderIso I K hI hM)
    have he := hdM.trans (hd.trans hdN.symm)
    obtain ⟨g⟩ := HilbertDimension.nonempty_iso_iff.mpr he
    exact ⟨relabelSum (orderIsoOfLanguageIso a) g⟩

omit [OrderBot I] [NoMaxOrder I] [SuccOrder I] [OrderBot J] [NoMaxOrder J] [SuccOrder J] in
/-- Step 4 for countable models of the natural order, with their canonical least points. -/
theorem stepFour (hI : OrderPresentation.ModelsNat I) (hJ : OrderPresentation.ModelsNat J) :
    letI := OrderPresentation.orderBotOfModelsNat hI
    letI := OrderPresentation.orderBotOfModelsNat hJ
    Nonempty (BanachSum I K ≃ₗᵢ[ℝ] BanachSum J K') ↔
      Nonempty (I ≃o J) ∧ HilbertDimension.dimension K = HilbertDimension.dimension K' := by
  letI := OrderPresentation.orderBotOfModelsNat hI
  letI := OrderPresentation.orderBotOfModelsNat hJ
  letI := OrderPresentation.noMaxOfModelsNat hI
  letI := OrderPresentation.noMaxOfModelsNat hJ
  letI := OrderPresentation.succOrderOfModelsNat hI
  letI := OrderPresentation.succOrderOfModelsNat hJ
  exact isometry_iff hI hJ

end Criterion

end
end YTheoryNIP.StepFour
