import YTheoryNIP.PowerBackAndForth
import YTheoryNIP.SuccessorInclusion

/-! Elementary equivalence of the full coordinate models by countable back-and-forth. -/

namespace YTheoryNIP.Lemma37

open Filter OmittedColumnPower OrderPowerTypes CoordinatePowerRelabel OrderPowerRelabel
open CoordinatePositions PowerBackAndForth
open ContinuousLogic IntrinsicFormula
open NormFormula NormFormula.HalfGraph
open scoped FirstOrder

noncomputable section

theorem nat_models : OrderPresentation.ModelsNat ℕ := by
  have h : OrderPresentation.structureOfOrder ℕ = OrderRelativization.natOrderStructure := by
    apply FirstOrder.Language.Structure.ext
    · funext n f
      cases f
    · funext n r a
      cases r
      rfl
  unfold OrderPresentation.ModelsNat
  rw [h]
  infer_instance

variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [Countable I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J] [Countable J] (U : Ultrafilter ℕ)

def invisibleIso : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U :=
  complementIso U basedEquiv (columnsEquiv basedEquiv basedEquiv_bot)

def emptyPosition (hI : OrderPresentation.ModelsNat I) (hJ : OrderPresentation.ModelsNat J) :
    Position (I := I) (J := J) U where
  size := 0
  left := Fin.elim0
  labels := germCongr U basedEquiv
  bot_eq := by
    change ((fun _ : ℕ => basedEquiv (I := I) (J := J) ⊥) : GermOf U J) = ⊥
    rw [basedEquiv_bot]
    rfl
  same := by
    have he : germCongr U (basedEquiv (I := I) (J := J)) ∘ Fin.elim0 = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [he]
    exact SameType.empty (modelsNat_germ U hI) (modelsNat_germ U hJ)

theorem sum_elementarilyEquivalent (hI : OrderPresentation.ModelsNat I)
    (hJ : OrderPresentation.ModelsNat J) :
    ElementarilyEquivalent (BanachBallPower.banachPre (OmittedColumn.BanachSum I ℝ))
      (BanachBallPower.banachPre (OmittedColumn.BanachSum J ℝ)) := by
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  let d := invisibleIso (I := I) (J := J) U
  let p := emptyPosition U hI hJ
  let dI := BanachBallPower.diagonalElementary U (OmittedColumn.BanachSum I ℝ)
  let dJ := BanachBallPower.diagonalElementary U (OmittedColumn.BanachSum J ℝ)
  intro φ
  refine (dI.sentenceValue_eq φ).trans ?_
  refine Eq.trans ?_ (dJ.sentenceValue_eq φ).symm
  apply Alignment.realizes_eq (positions ℝ U d hU) (positions_forth ℝ U d hU) (positions_back ℝ U d hU)
  refine ⟨_, ⟨p,rfl⟩, (fun i => Fin.elim0 i), ?_, ?_⟩ <;> exact Subsingleton.elim _ _

/-- Lemma 3.7, elementary equivalence in the pure rational Banach-ball language. -/
theorem full_elementarilyEquivalent (hI : OrderPresentation.ModelsNat I)
    (hJ : OrderPresentation.ModelsNat J) :
    ElementarilyEquivalent (BanachBallPower.banachPre (StepThree.Full I))
      (BanachBallPower.banachPre (StepThree.Full J)) := by
  intro φ
  exact (BanachBallPower.ballElementaryOfEquiv (StepThree.fullIso I).symm).sentenceValue_eq φ |>.trans
    ((sum_elementarilyEquivalent hI hJ φ).trans
      ((BanachBallPower.ballElementaryOfEquiv (StepThree.fullIso J)).sentenceValue_eq φ))

omit [OrderBot I] [NoMaxOrder I] [OrderBot J] [NoMaxOrder J] in
theorem full_elementarilyEquivalent_modelsNat (hI : OrderPresentation.ModelsNat I)
    (hJ : OrderPresentation.ModelsNat J) :
    ElementarilyEquivalent (BanachBallPower.banachPre (StepThree.Full I))
      (BanachBallPower.banachPre (StepThree.Full J)) := by
  letI : OrderBot I := OrderPresentation.orderBotOfModelsNat hI
  letI : OrderBot J := OrderPresentation.orderBotOfModelsNat hJ
  letI : NoMaxOrder I := OrderPresentation.noMaxOfModelsNat hI
  letI : NoMaxOrder J := OrderPresentation.noMaxOfModelsNat hJ
  exact full_elementarilyEquivalent hI hJ

theorem full_elementarilyEquivalent_concrete (hI : OrderPresentation.ModelsNat I) :
    ElementarilyEquivalent (BanachBallPower.banachPre (StepThree.Full I)) concreteY :=
  fun φ => (full_elementarilyEquivalent hI nat_models φ).trans (SuccessorInclusion.nat_full_equivalent φ)

/-- Step 3, with elementary equivalence of the full model supplied by Lemma 3.7. -/
theorem stepThree {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (hI : OrderPresentation.ModelsNat I) :
    Theory.Models theoryY (BanachBallPower.banachPre (OmittedColumn.BanachSum I K)) :=
  StepThree.stepThree I (full_elementarilyEquivalent_concrete hI)

omit [OrderBot I] [NoMaxOrder I] in
theorem stepThree_modelsNat {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (hI : OrderPresentation.ModelsNat I) :
    letI : OrderBot I := OrderPresentation.orderBotOfModelsNat hI
    letI : NoMaxOrder I := OrderPresentation.noMaxOfModelsNat hI
    Theory.Models theoryY (BanachBallPower.banachPre (OmittedColumn.BanachSum I K)) := by
  letI : OrderBot I := OrderPresentation.orderBotOfModelsNat hI
  letI : NoMaxOrder I := OrderPresentation.noMaxOfModelsNat hI
  exact stepThree hI

end
end YTheoryNIP.Lemma37
