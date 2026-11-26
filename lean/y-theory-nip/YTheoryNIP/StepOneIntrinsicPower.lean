import YTheoryNIP.StepOneBallUltrapower
import YTheoryNIP.StepOneAmbientEdges

/-! The intrinsic edge predicate in the completed rational-ball ultrapower. -/

namespace YTheoryNIP.StepOne

open Filter ContinuousLogic ContinuousLogic.Examples IntrinsicFormula CellGraph
open NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph
open scoped Topology NNReal ENNReal RealInnerProductSpace

noncomputable section

variable {Ω : Type*} (U : Ultrafilter Ω)

/-- The completed rational-ball ultrapower is an actual model of the same theory. -/
def ultrapowerModel : SecondBallModel where
  model := ballPower U
  modelsY := ((ReducedProduct.diagonalCompletedElementaryEmbedding U concreteY).models_iff
    theoryY).mp (Theory.models_completeTheory concreteY)
  complete := ReducedProduct.completedReducedProductCompleteSpace U (fun _ => concreteY) (2 : ℚ≥0)

private theorem edgeValue_continuous :
    Continuous (edgeValue (ballPower U).toPrestructure) := by
  apply (show LipschitzWith 1 (edgeValue (ballPower U).toPrestructure) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (edge_lipschitz_of_models _ (ultrapowerModel U).modelsY
    (Fin.cons x (fun _ => y))).trans ((hDist_laws _ (ultrapowerModel U).modelsY x y y).2.2.2.1)

theorem ball_edgeValue_eq_infDist (x : (ballPower U).Carrier (2 : ℚ≥0)) :
    edgeValue (ballPower U).toPrestructure x =
      Metric.infDist (ballToHilbert U 2 x) (ultraEdges U) := by
  apply isClosed_property
    ((ReducedProduct.rawPrestructure U (fun _ => concreteY)).denseRange_toCompletedCarrier (2 : ℚ≥0))
    (isClosed_eq (edgeValue_continuous U)
      ((Metric.lipschitz_infDist_pt (ultraEdges U)).continuous.comp (ballToHilbert_continuous U 2)))
    ?_ x
  intro a
  change edgeValue (ballPower U).toPrestructure (ballClass U 2 a) =
    Metric.infDist (ballToHilbert U 2 (ballClass U 2 a)) (ultraEdges U)
  rw [edgeValue, ballToHilbert_ballClass]
  rw [← show hilbertNormValue (ballPower U).toPrestructure 2 (ballClass U 2 a) ^ 2 =
      hilbertSquareValue (ballPower U).toPrestructure 2 (ballClass U 2 a) from
    Real.sq_sqrt (hilbertSquareValue_nonneg _ 2 (by norm_num) _)]
  rw [ball_hilbert_eq_norm U 2 (by norm_num) a]
  have h := infDist_ultraEdges_sq U (ofBounded U (hilbertFamily U 2 a))
  rw [ball_q_eq_coordinate_sup U 2 (by norm_num) a, ← h, max_eq_right (sq_nonneg _),
    Real.sqrt_sq Metric.infDist_nonneg]

theorem mem_intrinsic_edges_iff (x : (ballPower U).Carrier (2 : ℚ≥0)) :
    edgeValue (ballPower U).toPrestructure x = 0 ↔ ballToHilbert U 2 x ∈ ultraEdges U := by
  rw [ball_edgeValue_eq_infDist]
  exact ((ultraEdges_closed U).mem_iff_infDist_zero (ultraEdges_nonempty U)).symm

private def pairBall (e : Cell ℕ) : RationalNormBall Y 2 :=
  ⟨SignedQuotient.pairVector e,
    SignedQuotient.norm_signedVector_le_two ⟨_, e, Or.inl rfl⟩⟩

private def representativeCell (i j : Ω → ℕ) (w : Ω) : Cell ℕ :=
  if h : i w < j w then ⟨i w, j w, h⟩ else corner

theorem exists_ball_pair (e : Cell (Index U)) :
    ∃ y : BallFamily U 2, ballToHilbert U 2 (ballClass U 2 y) = ultraPair U e := by
  rcases e with ⟨a, b, hab⟩
  induction a, b using Germ.inductionOn₂ with
  | _ i j =>
    let y (w : Ω) := pairBall (representativeCell i j w)
    refine ⟨y, ?_⟩
    change ballToHilbert U 2 (ballClass U 2 y) =
      (1 / Real.sqrt 2 : ℝ) • (ultraCoordinate U false (i : Index U) + ultraCoordinate U true (j : Index U))
    rw [ballToHilbert_ballClass, ultraCoordinate_rep, ultraCoordinate_rep,
      ← ofBounded_add, ← ofBounded_smul]
    apply ofBounded_eq_of_eventuallyEq U
    filter_upwards [(index_lt_iff U i j).mp hab] with w hw
    change (y w).val.toHilbert = (1 / Real.sqrt 2 : ℝ) • (xVector (i w) + yVector (j w))
    simp [y, pairBall, representativeCell, hw, SignedQuotient.pairVector]

private theorem tendsto_ball_inner (x y : BallFamily U 2) :
    Tendsto (fun w => ⟪(x w).val.toHilbert, (y w).val.toHilbert⟫) U
      (𝓝 (hilbertInnerValue (ballPower U).toPrestructure 2 2
        (Fin.cons (ballClass U 2 x) (fun _ => ballClass U 2 y)))) := by
  let a : (i : Fin 2) → BallFamily U (pairContext 2 2 i) := Fin.cons x (fun _ => y)
  have hp := tendsto_ball_formula_assignment U (plusSquareFormula 2 2) a
  have hm := tendsto_ball_formula_assignment U (minusSquareFormula 2 2) a
  have hh := (hp.sub hm).div_const (4 * squareScale (2 + 2))
  have he : (fun w => hilbertInnerValue concreteY 2 2 (fun i => a i w)) =
      (fun w => ⟪(x w).val.toHilbert, (y w).val.toHilbert⟫) := by
    funext w
    rw [hilbertInnerValue_Y 2 2 (by norm_num)]
    rfl
  rw [← he]
  have ha : (fun i => ballClass U (pairContext 2 2 i) (a i)) =
      Fin.cons (ballClass U 2 x) (fun _ => ballClass U 2 y) := by
    funext i
    fin_cases i <;> rfl
  rw [ha] at hh
  exact hh

theorem ball_hilbertInner_eq (x y : (ballPower U).Carrier (2 : ℚ≥0)) :
    hilbertInnerValue (ballPower U).toPrestructure 2 2 (Fin.cons x (fun _ => y)) =
      ⟪ballToHilbert U 2 x, ballToHilbert U 2 y⟫ := by
  let g := ballClass U 2
  have hg : DenseRange g :=
    (ReducedProduct.rawPrestructure U (fun _ => concreteY)).denseRange_toCompletedCarrier (2 : ℚ≥0)
  let a (p : (ballPower U).Carrier (2 : ℚ≥0) × (ballPower U).Carrier (2 : ℚ≥0)) :
      (ballPower U).toPrestructure.Assignment (pairContext 2 2) :=
    Fin.cons p.1 (fun _ => p.2)
  have ha : Continuous a := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  let N := (ballPower U).toPrestructure
  have hf (φ : Formula language (pairContext 2 2)) :
      Continuous (fun p => (φ.realize N (a p) : ℝ)) :=
    continuous_subtype_val.comp ((φ.realize_uniformContinuous N).continuous.comp ha)
  have hc : Continuous (fun p => hilbertInnerValue N 2 2 (a p)) :=
    ((hf (plusSquareFormula 2 2)).sub (hf (minusSquareFormula 2 2))).div_const _
  apply isClosed_property (hg.prodMap hg)
    (isClosed_eq hc (((ballToHilbert_continuous U 2).comp continuous_fst).inner
      ((ballToHilbert_continuous U 2).comp continuous_snd))) ?_ (x,y)
  rintro ⟨i,j⟩
  change hilbertInnerValue N 2 2 (Fin.cons (g i) (fun _ => g j)) =
    ⟪ballToHilbert U 2 (ballClass U 2 i), ballToHilbert U 2 (ballClass U 2 j)⟫
  rw [ballToHilbert_ballClass, ballToHilbert_ballClass]
  exact tendsto_nhds_unique (tendsto_ball_inner U i j)
    (tendsto_inner_ofBounded U (hilbertFamily U 2 i) (hilbertFamily U 2 j))

theorem ballToHilbert_negPoint_ballClass (x : BallFamily U 2) :
    ballToHilbert U 2 (negPoint (ballPower U).toPrestructure (ballClass U 2 x)) =
      -ballToHilbert U 2 (ballClass U 2 x) := by
  let N := ReducedProduct.rawPrestructure U (fun _ => concreteY)
  have hn := N.completionEmbedding.map_function (RationalBallFunction.neg (2 : ℚ≥0))
    (fun _ => x)
  change ballClass U 2 (fun w => negPoint concreteY (x w)) =
    negPoint (ballPower U).toPrestructure (ballClass U 2 x) at hn
  rw [← hn, ballToHilbert_ballClass, ballToHilbert_ballClass, ← neg_one_smul ℝ, ← ofBounded_smul]
  apply ofBounded_eq_of_eventuallyEq U
  exact .of_forall fun w => by
    change (negPoint concreteY (x w) : RationalNormBall Y 2).val.toHilbert =
      (-1 : ℝ) • (x w).val.toHilbert
    simp [negPoint_Y]


/-- The actual intrinsic zero set maps onto precisely the signed coordinate pairs. -/
theorem image_intrinsic_edges :
    ballToHilbert U 2 '' {x | edgeValue (ballPower U).toPrestructure x = 0} = ultraEdges U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_intrinsic_edges_iff U x).mp hx
  · intro hy
    obtain ⟨e, rfl | rfl⟩ := hy
    · obtain ⟨x, hx⟩ := exists_ball_pair U e
      exact ⟨ballClass U 2 x, (mem_intrinsic_edges_iff U _).mpr
        (hx.symm ▸ ⟨e, Or.inl rfl⟩), hx⟩
    · obtain ⟨a, ha⟩ := exists_ball_pair U e
      let x := negPoint (ballPower U).toPrestructure (ballClass U 2 a)
      have hx : ballToHilbert U 2 x = -ultraPair U e :=
        (ballToHilbert_negPoint_ballClass U a).trans (congrArg Neg.neg ha)
      exact ⟨x, (mem_intrinsic_edges_iff U x).mpr (hx.symm ▸ ⟨e, Or.inr rfl⟩), hx⟩

end
end YTheoryNIP.StepOne
