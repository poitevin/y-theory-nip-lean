import YTheoryNIP.StepOneIntrinsicPower

/-! The cell graph of the intrinsic quotient in the rational-ball ultrapower. -/

namespace YTheoryNIP.StepOne

open FirstOrder Filter ContinuousLogic IntrinsicFormula CellGraph
open scoped FirstOrder RealInnerProductSpace NNReal

noncomputable section

variable {Ω : Type} (U : Ultrafilter Ω)

private def positiveFamily (e : Cell (Index U)) : BallFamily U 2 :=
  Classical.choose (exists_ball_pair U e)

/-- The positive representative of an index cell in the intrinsic zero set. -/
def powerPair (e : Cell (Index U)) : Edge (ultrapowerModel U) :=
  ⟨ballClass U 2 (positiveFamily U e), (mem_intrinsic_edges_iff U _).mpr
    ((Classical.choose_spec (exists_ball_pair U e)).symm ▸ ⟨e, Or.inl rfl⟩)⟩

@[simp] theorem ballToHilbert_powerPair (e : Cell (Index U)) :
    ballToHilbert U 2 (powerPair U e).val = ultraPair U e :=
  Classical.choose_spec (exists_ball_pair U e)

@[simp] theorem ballToHilbert_neg_powerPair (e : Cell (Index U)) :
    ballToHilbert U 2 (negEdge (ultrapowerModel U) (powerPair U e)).val = -ultraPair U e :=
  (ballToHilbert_negPoint_ballClass U (positiveFamily U e)).trans
    (congrArg Neg.neg (ballToHilbert_powerPair U e))

theorem powerEdge_cases (x : Edge (ultrapowerModel U)) :
    ∃ e, x = powerPair U e ∨ x = negEdge (ultrapowerModel U) (powerPair U e) := by
  obtain ⟨e, h | h⟩ := (mem_intrinsic_edges_iff U x.val).mp x.property
  · exact ⟨e, Or.inl (Subtype.ext (ballToHilbert_injective U 2 (h.trans
        (ballToHilbert_powerPair U e).symm)))⟩
  · exact ⟨e, Or.inr (Subtype.ext (ballToHilbert_injective U 2 (h.trans
        (ballToHilbert_neg_powerPair U e).symm)))⟩

abbrev powerClass (e : Cell (Index U)) : IntrinsicSignClass (ultrapowerModel U) :=
  classOfEdge (ultrapowerModel U) (powerPair U e)

private theorem powerClass_bijective : Function.Bijective (powerClass U) := by
  constructor
  · intro e f h
    have h' : powerPair U e = powerPair U f ∨
        powerPair U e = negEdge (ultrapowerModel U) (powerPair U f) := Quotient.exact h
    have hpos : ⟪ultraPair U e, ultraPair U e⟫ = 1 := by rw [ultraPair_inner]; norm_num
    rcases h' with h' | h'
    · by_contra hne
      have hv := congrArg (fun x : Edge (ultrapowerModel U) => ballToHilbert U 2 x.val) h'
      simp only [ballToHilbert_powerPair] at hv
      have hh := ultraPair_inner_le_half U hne
      rw [← hv, hpos] at hh
      norm_num at hh
    · have hv := congrArg (fun x : Edge (ultrapowerModel U) => ballToHilbert U 2 x.val) h'
      simp only [ballToHilbert_powerPair, ballToHilbert_neg_powerPair] at hv
      have hh := ultraPair_inner_nonneg U e f
      have hneg : ultraPair U f = -ultraPair U e := by rw [hv, neg_neg]
      rw [hneg, inner_neg_right, hpos] at hh
      norm_num at hh
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨e, h | h⟩ := powerEdge_cases U x
      · exact ⟨e, congrArg (classOfEdge _) h.symm⟩
      · refine ⟨e, (Quotient.sound (Or.inr ?_)).trans (congrArg (classOfEdge _) h.symm)⟩
        exact (negEdge_negEdge _ _).symm

/-- The positive pair map identifies the cell graph with the whole intrinsic
quotient of the rational-ball ultrapower. -/
def powerGraphIso : Cell (Index U) ≃[CellGraph.language] IntrinsicSignClass (ultrapowerModel U) where
  toEquiv := Equiv.ofBijective (powerClass U) (powerClass_bijective U)
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    change (intrinsicMu (ultrapowerModel U) (powerClass U (a 0)) (powerClass U (a 1)) : ℝ) = 1 ↔
      (a 0).row = (a 1).row ∨ (a 0).col = (a 1).col
    change (muFormula.realize (ballPower U).toPrestructure
      (Fin.cons (powerPair U (a 0)).val (fun _ => (powerPair U (a 1)).val)) : ℝ) = 1 ↔ _
    rw [eval_muFormula, ball_hilbertInner_eq, ballToHilbert_powerPair, ballToHilbert_powerPair]
    rw [min_eq_left_iff]
    exact ultraPair_reflexive_incidence U (a 0) (a 1)

/-- The graph map induced by the given rational-ball elementary embedding. -/
def powerCellEmbedding {M : SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre (ultrapowerModel U).pre) :
    IntrinsicSignClass M ↪ₑ[CellGraph.language] Cell (Index U) :=
  ambientCellEmbedding f (powerGraphIso U).symm

theorem power_recoveredIndices_models_nat {M : SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre (ultrapowerModel U).pre) :
    {i : Index U // i ∈ recoveredIndices (powerCellEmbedding U f)} ⊨
      CellGraph.language.completeTheory ℕ :=
  recoveredIndices_models_nat _ (interpretedOrder_models M)

theorem power_cell_mem_image_iff {M : SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre (ultrapowerModel U).pre)
    (e : Cell (Index U)) :
    e ∈ Set.range (powerCellEmbedding U f) ↔
      e.row ∈ recoveredIndices (powerCellEmbedding U f) ∧
      e.col ∈ recoveredIndices (powerCellEmbedding U f) :=
  cell_mem_image_iff _ e

private theorem powerCellEmbedding_class {M : SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre (ultrapowerModel U).pre) (x : Edge M) :
    powerClass U (powerCellEmbedding U f (classOfEdge M x)) =
      classOfEdge (ultrapowerModel U) (mapEdge f x) :=
  (powerGraphIso U).apply_symm_apply _

private theorem embeddedEdge_neg {M : SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre (ultrapowerModel U).pre) (x : Edge M) :
    mapEdge f (negEdge M x) = negEdge (ultrapowerModel U) (mapEdge f x) := by
  apply Subtype.ext
  exact f.toEmbedding.map_function
    (ContinuousLogic.Examples.RationalBallFunction.neg (2 : ℚ≥0)) (fun _ => x.val)

/-- The two representatives of every recovered cell, and only those, are in
the image of the source intrinsic edge set under the given embedding. -/
theorem power_signed_image_eq {M : SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre (ultrapowerModel U).pre) :
    Set.range (fun x : Edge M => ballToHilbert U 2 (mapEdge f x).val) =
      signedPairsOver (ultraRow U) (ultraColumn U) (recoveredIndices (powerCellEmbedding U f)) := by
  apply signed_image_eq (powerCellEmbedding U f)
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    let e := powerCellEmbedding U f (classOfEdge M x)
    refine ⟨e, ⟨classOfEdge M x, rfl⟩, ?_⟩
    have h : mapEdge f x = powerPair U e ∨
        mapEdge f x = negEdge (ultrapowerModel U) (powerPair U e) :=
      Quotient.exact (powerCellEmbedding_class U f x).symm
    rcases h with h | h
    · exact Or.inl (by dsimp only; rw [h, ballToHilbert_powerPair])
    · exact Or.inr (by dsimp only; rw [h, ballToHilbert_neg_powerPair])
  · rintro ⟨e, ⟨c, hc⟩, hy⟩
    induction c using Quotient.inductionOn with
    | _ x =>
      change powerCellEmbedding U f (classOfEdge M x) = e at hc
      have he : classOfEdge (ultrapowerModel U) (mapEdge f x) = powerClass U e := by
        rw [← hc, powerCellEmbedding_class]
      have h : mapEdge f x = powerPair U e ∨
          mapEdge f x = negEdge (ultrapowerModel U) (powerPair U e) := Quotient.exact he
      rcases hy with rfl | rfl <;> rcases h with h | h
      · exact ⟨x, by dsimp only; rw [h, ballToHilbert_powerPair]⟩
      · exact ⟨negEdge M x, by dsimp only; rw [embeddedEdge_neg, h, negEdge_negEdge, ballToHilbert_powerPair]⟩
      · exact ⟨negEdge M x, by dsimp only; rw [embeddedEdge_neg, h, ballToHilbert_neg_powerPair]⟩
      · exact ⟨x, by dsimp only; rw [h, ballToHilbert_neg_powerPair]⟩


end
end YTheoryNIP.StepOne
