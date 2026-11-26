import YTheoryNIP.StepFourNorm
import YTheoryNIP.StepTwoDistance

/-! The intrinsic signed pairs and their graph in the omitted-column model. -/

namespace YTheoryNIP.StepFour

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula OmittedColumn
open HilbertCoordinates FirstOrder CellGraph
open scoped ENNReal NNReal RealInnerProductSpace FirstOrder

noncomputable section

variable (I K : Type*) [LinearOrder I] [OrderBot I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def pair (e : Cell I) : HilbertSum I K :=
  (Real.sqrt 2)⁻¹ • WithLp.toLp 2 (row e.row + col (pairIndices I e).2, (0 : K))

theorem inner_pair (x : HilbertSum I K) (e : Cell I) :
    ⟪x, pair I K e⟫ = coordinate I e x.fst / Real.sqrt 2 := by
  rw [pair, real_inner_smul_right, WithLp.prod_inner_apply]
  change (Real.sqrt 2)⁻¹ * (⟪x.fst, row e.row + col (pairIndices I e).2⟫ +
    ⟪x.snd, (0 : K)⟫) = _
  rw [inner_zero_right, add_zero, inner_add_right, inner_row, inner_col, div_eq_mul_inv, mul_comm]
  rfl

theorem pair_inner (e f : Cell I) :
    ⟪pair I K e, pair I K f⟫ =
      ((if e.row = f.row then 1 else 0) + (if e.col = f.col then 1 else 0)) / (2 : ℝ) := by
  classical
  rw [inner_pair]
  simp only [CoordinateSeminorm.coordinate, pair, WithLp.smul_fst, WithLp.smul_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd, row, col,
    add_zero, zero_add, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (((Real.sqrt 2)⁻¹ * unit e.row f.row) +
    (Real.sqrt 2)⁻¹ * unit (pairIndices I e).2 (pairIndices I f).2) / Real.sqrt 2 = _
  rw [unit_apply, unit_apply]
  have hc : (pairIndices I e).2 = (pairIndices I f).2 ↔ e.col = f.col := Subtype.ext_iff
  have h : (Real.sqrt 2)⁻¹ / Real.sqrt 2 = (2 : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [if_congr hc rfl rfl, ← mul_add, mul_comm, mul_div_assoc, h, div_eq_mul_inv]

theorem pair_norm (e : Cell I) : ‖pair I K e‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, pair_inner]
  norm_num

theorem pair_inner_le_half {e f : Cell I} (h : e ≠ f) :
    ⟪pair I K e, pair I K f⟫ ≤ 1 / 2 := by
  classical
  rw [pair_inner]
  by_cases hr : e.row = f.row <;> by_cases hc : e.col = f.col
  · exact (h (Cell.ext hr hc)).elim
  all_goals simp [hr, hc]

theorem pair_inner_nonneg (e f : Cell I) :
    0 ≤ ⟪pair I K e, pair I K f⟫ := by
  classical
  rw [pair_inner]
  split_ifs <;> norm_num

theorem pair_reflexive_incidence (e f : Cell I) :
    1 ≤ 2 * |⟪pair I K e, pair I K f⟫| ↔ e.row = f.row ∨ e.col = f.col := by
  classical
  rw [abs_of_nonneg (pair_inner_nonneg I K e f), pair_inner]
  split_ifs <;> simp_all

def signedPairs : Set (HilbertSum I K) :=
  {x | ∃ e : Cell I, x = pair I K e ∨ x = -pair I K e}

theorem signedPairs_separated {x y : HilbertSum I K}
    (hx : x ∈ signedPairs I K) (hy : y ∈ signedPairs I K) (hne : x ≠ y) :
    1 ≤ dist x y := by
  have hdist (a b : HilbertSum I K)
      (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hi : ⟪a, b⟫ ≤ 1 / 2) : 1 ≤ dist a b := by
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    rw [ha, hb] at h
    nlinarith [norm_nonneg (a - b)]
  obtain ⟨e, rfl | rfl⟩ := hx <;> obtain ⟨f, rfl | rfl⟩ := hy
  · exact hdist _ _ (pair_norm I K e) (pair_norm I K f)
      (pair_inner_le_half I K (fun h => hne (congrArg (pair I K) h)))
  · apply hdist _ _ (pair_norm I K e) (by rw [norm_neg, pair_norm])
    rw [inner_neg_right]
    linarith [pair_inner_nonneg I K e f]
  · apply hdist _ _ (by rw [norm_neg, pair_norm]) (pair_norm I K f)
    rw [inner_neg_left]
    linarith [pair_inner_nonneg I K e f]
  · apply hdist _ _ (by rw [norm_neg, pair_norm]) (by rw [norm_neg, pair_norm])
    rw [inner_neg_left, inner_neg_right, neg_neg]
    exact pair_inner_le_half I K (fun h => hne (congrArg (fun e => -pair I K e) h))

theorem signedPairs_closed : IsClosed (signedPairs I K) :=
  Metric.isClosed_of_pairwise_le_dist zero_lt_one fun _ hx _ hy hne =>
    signedPairs_separated I K hx hy hne

private def signedFamily (i : Bool × Cell I) : HilbertSum I K :=
  if i.1 then pair I K i.2 else -pair I K i.2

private theorem range_signedFamily : Set.range (signedFamily I K) = signedPairs I K := by
  ext x
  constructor
  · rintro ⟨⟨b, e⟩, rfl⟩
    cases b
    · exact ⟨e, Or.inr rfl⟩
    · exact ⟨e, Or.inl rfl⟩
  · rintro ⟨e, rfl | rfl⟩
    · exact ⟨(true, e), rfl⟩
    · exact ⟨(false, e), rfl⟩

private theorem signedFamily_inner_abs (x : HilbertSum I K) (i : Bool × Cell I) :
    |⟪x, signedFamily I K i⟫| = |coordinate I i.2 x.fst| / Real.sqrt 2 := by
  have h : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg _)
  rcases i with ⟨b, e⟩
  cases b
  · change |⟪x, -pair I K e⟫| = _
    rw [inner_neg_right, abs_neg, inner_pair, abs_div, h]
  · change |⟪x, pair I K e⟫| = _
    rw [inner_pair, abs_div, h]

variable [NoMaxOrder I] [SuccOrder I]

theorem infDist_signedPairs_sq (x : HilbertSum I K) :
    Metric.infDist x (signedPairs I K) ^ 2 =
      ‖x‖ ^ 2 + 1 - Real.sqrt 2 * q I x.fst := by
  letI : Nonempty (Cell I) := ⟨corner⟩
  let v := signedFamily I K
  have hu (i : Bool × Cell I) : ‖v i‖ = 1 := by
    rcases i with ⟨b, e⟩
    cases b <;> simp [v, signedFamily, pair_norm]
  have hn (i : Bool × Cell I) : ∃ j, v j = -v i := by
    rcases i with ⟨b, e⟩
    refine ⟨(!b, e), ?_⟩
    cases b <;> simp [v, signedFamily]
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : BddAbove (Set.range fun i => |⟪x, v i⟫|) :=
    ⟨‖x‖, Set.forall_mem_range.mpr fun i => by simpa only [hu, mul_one] using abs_real_inner_le_norm x (v i)⟩
  have hsup : (⨆ i, |⟪x, v i⟫|) = q I x.fst / Real.sqrt 2 := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [signedFamily_inner_abs]
      exact div_le_div_of_nonneg_right (abs_coordinate_le_q I i.2 x.fst) hs.le
    · apply (div_le_iff₀ hs).mpr
      rw [q_apply]
      apply ciSup_le
      intro e
      exact (div_le_iff₀ hs).mp ((signedFamily_inner_abs I K x (true, e)).symm ▸ le_ciSup hb (true, e))
  rw [← range_signedFamily, StepTwo.infDist_signed_units_sq v hu hn, hsup]
  have he : 2 * (q I x.fst / Real.sqrt 2) = Real.sqrt 2 * q I x.fst := by
    calc
      _ = (2 * q I x.fst) / Real.sqrt 2 := by ring
      _ = _ := (div_eq_iff hs.ne').mpr (by rw [mul_right_comm, ← pow_two, hsq])
  rw [he]

variable [CompleteSpace K]
  (hM : Theory.Models theoryY (banachModel (BanachSum I K)))

abbrev sumModel := SecondBallModel.ofBanach (BanachSum I K) hM

include hM in
omit [CompleteSpace K] in
theorem edgeValue_sum (x : RationalNormBall (BanachSum I K) 2) :
    edgeValue (banachModel (BanachSum I K)) x = Metric.infDist x.val.val (signedPairs I K) := by
  have hh : hilbertSquareValue (banachModel (BanachSum I K)) 2 x = ‖x.val.val‖ ^ 2 := by
    rw [hilbertSquareValue, eval_hilbertSquareFormula_sum I K 2 (by norm_num),
      mul_comm, mul_div_cancel_right₀ _ (squareScale_pos 2 (by norm_num)).ne']
  have hq : qValue (banachModel (BanachSum I K)) 2 x = q I x.val.val.fst :=
    (recover_eq_ball .seminorm hM (by norm_num) x).symm.trans (recover_q_sum I K hM x.val)
  rw [edgeValue, hh, hq, ← infDist_signedPairs_sq, max_eq_right (sq_nonneg _),
    Real.sqrt_sq Metric.infDist_nonneg]

include hM in
omit [CompleteSpace K] in
theorem edge_zero_iff_signedPair (x : RationalNormBall (BanachSum I K) 2) :
    edgeValue (banachModel (BanachSum I K)) x = 0 ↔ x.val.val ∈ signedPairs I K := by
  rw [edgeValue_sum I K hM]
  have hn : (signedPairs I K).Nonempty := ⟨pair I K corner, corner, Or.inl rfl⟩
  rw [← Metric.mem_closure_iff_infDist_zero hn, (signedPairs_closed I K).closure_eq]

private def pairBall (e : Cell I) : RationalNormBall (BanachSum I K) 2 := by
  let x : BanachSum I K := ⟨pair I K e⟩
  refine ⟨x, ?_⟩
  have h := (recover_comparisons hM x).2.1
  rw [recover_h_sum I K hM] at h
  change ‖x‖ ≤ Real.sqrt 3 * ‖pair I K e‖ at h
  rw [pair_norm, mul_one] at h
  exact h.trans (by norm_num; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num))

def pairEdge (e : Cell I) : Edge (sumModel I K hM) :=
  ⟨pairBall I K hM e, (edge_zero_iff_signedPair I K hM _).mpr ⟨e, Or.inl rfl⟩⟩

private abbrev edgeVal (e : Edge (sumModel I K hM)) : HilbertSum I K :=
  (e.val : RationalNormBall (BanachSum I K) 2).val.val

private theorem pairClass_bijective :
    Function.Bijective (fun e => classOfEdge _ (pairEdge I K hM e)) := by
  constructor
  · intro e f he
    have h' : pairEdge I K hM e = pairEdge I K hM f ∨
      pairEdge I K hM e = negEdge _ (pairEdge I K hM f) := Quotient.exact he
    have hd : ⟪pair I K e, pair I K e⟫ = 1 := by rw [pair_inner]; norm_num
    rcases h' with h' | h'
    · by_contra hne
      have hv : pair I K e = pair I K f := congrArg (edgeVal I K hM) h'
      have hh := pair_inner_le_half I K hne
      rw [← hv, hd] at hh
      norm_num at hh
    · have hv : pair I K e = -pair I K f := congrArg (edgeVal I K hM) h'
      have hn : pair I K f = -pair I K e := by rw [hv, neg_neg]
      have hh := pair_inner_nonneg I K e f
      rw [hn, inner_neg_right, hd] at hh
      norm_num at hh
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨e, h | h⟩ := (edge_zero_iff_signedPair I K hM x.val).mp x.property
      · exact ⟨e, congrArg (classOfEdge _) (Subtype.ext (Subtype.ext ((NormFormula.AugmentedSpace.linearEquiv (sumQ I K)).injective h.symm)))⟩
      · have h' : x = negEdge _ (pairEdge I K hM e) :=
          Subtype.ext (Subtype.ext ((NormFormula.AugmentedSpace.linearEquiv (sumQ I K)).injective h))
        refine ⟨e, (Quotient.sound (Or.inr ?_)).trans (congrArg (classOfEdge _) h'.symm)⟩
        exact (negEdge_negEdge _ _).symm

private def recoveredIso : HilbertCarrier (BanachSum I K) hM ≃ₗᵢ[ℝ] HilbertSum I K where
  toLinearEquiv := (HilbertCarrier.continuousLinearEquiv (hE := hM)).toLinearEquiv.trans
    (hilbertEquiv I K).toLinearEquiv
  norm_map' x := (recover_h_sum I K hM x.val).symm

/-- The reflexive signed-pair graph in the concrete model, in the language of Lemma 3.3. -/
def sumGraphIso : Cell I ≃[CellGraph.language] IntrinsicSignClass (sumModel I K hM) where
  toEquiv := Equiv.ofBijective _ (pairClass_bijective I K hM)
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    change (muFormula.realize (banachModel (BanachSum I K))
      (Fin.cons (pairEdge I K hM (a 0)).val (fun _ => (pairEdge I K hM (a 1)).val)) : ℝ) = 1 ↔
      (a 0).row = (a 1).row ∨ (a 0).col = (a 1).col
    rw [eval_muFormula, hilbertInnerValue_recovered hM (by norm_num : (0 : ℚ≥0) < 2 + 2), ← (recoveredIso I K hM).inner_map_map,
      min_eq_left_iff]
    exact pair_reflexive_incidence I K (a 0) (a 1)

end
end YTheoryNIP.StepFour
