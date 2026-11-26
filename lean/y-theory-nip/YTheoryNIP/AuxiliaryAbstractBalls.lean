import YTheoryNIP.AuxiliaryBallRestriction
import YTheoryNIP.AuxiliaryConcrete

/-! Transfer of radial witnesses to complete auxiliary models. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples Filter NormFormula
open scoped NNReal Topology

noncomputable section

/-- The norm excess, decoded from the norm formula on a Hilbert sort. -/
def rawExcess (M : Prestructure language) (R : ℚ≥0) (x : M.Carrier (some R)) : ℝ :=
  max 0 (normScale R * ((normFormula R).realize M (fun _ => x) : ℝ) - (R : ℝ))

theorem rawExcess_nonneg (M : Prestructure language) (R : ℚ≥0) (x : M.Carrier (some R)) :
    0 ≤ rawExcess M R x := le_max_left _ _

theorem rawExcess_continuous (M : Prestructure language) (R : ℚ≥0) :
    Continuous (rawExcess M R) := by
  have h : Continuous fun x : M.Carrier (some R) => ((normFormula R).realize M (fun _ => x) : ℝ) :=
    continuous_subtype_val.comp ((Formula.realize_uniformContinuous _ M).continuous.comp
      (continuous_pi fun _ => continuous_id))
  exact continuous_const.max ((h.const_mul _).sub continuous_const)

theorem rawExcess_concrete (R : ℚ≥0) (x : RationalNormBall NormFormula.HalfGraph.HilbertSpace R) :
    rawExcess concrete.toPrestructure R x =
      BanachBallRadial.excess (q concreteAxes) (R : ℝ) x.val := by
  rw [rawExcess,normFormula_eval,mul_div_cancel₀ _ (normScale_pos R).ne']
  rfl

private abbrev nearContext (R : ℚ≥0) :=
  Context.cons (some R) (Context.cons (some R) (Context.empty language))

private def nearArgs (R : ℚ≥0) (M : Prestructure language)
    (x y : M.Carrier (some R)) : M.Assignment (nearContext R) :=
  hcons R M y (hcons R M x (fun i => i.elim0))

private def nearExpression (R : ℚ≥0) (v : Fin 3 → TruthValue) : ℝ :=
  max (max 0 (normScale R * (v 0 : ℝ) - (R : ℝ)))
    (IntrinsicFormula.boundary R * (v 1 : ℝ) -
      max 0 (normScale R * (v 2 : ℝ) - (R : ℝ)))

private def nearBody (R : ℚ≥0) : Formula language (nearContext R) :=
  let y : HTerm (nearContext R) R := .variable (.ofIndex 0)
  let x : HTerm (nearContext R) R := .variable (.ofIndex 1)
  .connective (Connective.ofContinuous (IntrinsicFormula.encode ∘ nearExpression R)
    (IntrinsicFormula.continuous_encode.comp (by unfold nearExpression; fun_prop)))
    ![liftUnary (normFormula R) y, .distance x y, liftUnary (normFormula R) x]

private def nearSentence (R : ℚ≥0) : Formula.Sentence language :=
  .iSup (some R) (.iInf (some R) (nearBody R))

private theorem nearBody_eval (M : Prestructure language) (R : ℚ≥0)
    (x y : M.Carrier (some R)) :
    (nearBody R).realize M (nearArgs R M x y) =
      IntrinsicFormula.encode (max (rawExcess M R y) (dist x y - rawExcess M R x)) := by
  rw [nearBody,Formula.realize.eq_def]
  change IntrinsicFormula.encode
    (max (max 0 (normScale R * ((liftUnary (normFormula R) (.variable (.ofIndex 0) : HTerm (nearContext R) R)).realize
      M (nearArgs R M x y) : ℝ) - (R : ℝ)))
      (IntrinsicFormula.boundary R * (normalizedDistance M (some R) x y : ℝ) -
        max 0 (normScale R * ((liftUnary (normFormula R) (.variable (.ofIndex 1) : HTerm (nearContext R) R)).realize
          M (nearArgs R M x y) : ℝ) - (R : ℝ)))) = _
  rw [realize_liftUnary,realize_liftUnary,normalizedDistance_coe,NNReal.coe_div,coe_nndist]
  change IntrinsicFormula.encode (max (rawExcess M R y)
    (IntrinsicFormula.boundary R * (dist x y / IntrinsicFormula.boundary R) -
      rawExcess M R x)) = _
  rw [mul_div_cancel₀ _ (IntrinsicFormula.boundary_pos R).ne']

private theorem nearSentence_concrete (R : ℚ≥0) :
    (nearSentence R).sentenceValue concrete.toPrestructure = ⊥ := by
  change (⨆ x : RationalNormBall NormFormula.HalfGraph.HilbertSpace R,
    ⨅ y : RationalNormBall NormFormula.HalfGraph.HilbertSpace R,
      (nearBody R).realize concrete.toPrestructure (nearArgs R concrete.toPrestructure x y))
    = (⊥ : TruthValue)
  apply le_antisymm _ bot_le
  apply iSup_le
  intro x
  let y := BanachBallRadial.projectBall (q concreteAxes) (by positivity : 0 ≤ (R : ℝ)) x
  apply (iInf_le _ y).trans
  rw [nearBody_eval,rawExcess_concrete,rawExcess_concrete,
    BanachBallRadial.excess_projectBall]
  change IntrinsicFormula.encode (max 0 (dist x.val y.val -
    BanachBallRadial.excess (q concreteAxes) (R : ℝ) x.val)) ≤ ⊥
  have hy : dist x.val y.val ≤ BanachBallRadial.excess (q concreteAxes) (R : ℝ) x.val :=
    BanachBallRadial.dist_project_le _ (by positivity) x.val
  rw [max_eq_left (sub_nonpos.mpr hy)]
  have hzero : IntrinsicFormula.encode 0 = (⊥ : TruthValue) := by
    apply Subtype.ext
    change min 1 (max 0 0) = (0 : ℝ)
    norm_num
  exact hzero.le

/-- The one-sided radial witness estimate transfers as a continuous
sentence, without a standard-carrier assumption on the model. -/
theorem exists_approximate_radial_witness (M : Prestructure language)
    (hM : Theory.Models theory M) (R : ℚ≥0) (x : M.Carrier (some R))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : M.Carrier (some R),
      rawExcess M R y < δ ∧ dist x y < rawExcess M R x + δ := by
  have hval : (nearSentence R).sentenceValue M = ⊥ :=
    ((Theory.elementarilyEquivalent_of_models_completeTheory _ _ hM) (nearSentence R)).symm.trans
      (nearSentence_concrete R)
  let f (y : M.Carrier (some R)) := (nearBody R).realize M (nearArgs R M x y)
  have hf : (⨅ y, f y) = ⊥ := by
    apply le_antisymm _ bot_le
    have h := le_iSup (fun z : M.Carrier (some R) => ⨅ y : M.Carrier (some R),
      (nearBody R).realize M (nearArgs R M z y)) x
    change (⨅ y, f y) ≤ (nearSentence R).sentenceValue M at h
    rwa [hval] at h
  have hreal : (⨅ y, (f y : ℝ)) = 0 := by
    rw [← Set.Icc.coe_iInf zero_le_one,hf]
    rfl
  obtain ⟨y,hy⟩ := exists_lt_of_ciInf_lt
    (show (⨅ y, (f y : ℝ)) < min δ 1 by rw [hreal]; positivity)
  change ((nearBody R).realize M (nearArgs R M x y) : ℝ) < min δ 1 at hy
  rw [nearBody_eval] at hy
  change min 1 (max 0 (max (rawExcess M R y) (dist x y - rawExcess M R x))) < min δ 1 at hy
  have h := (min_lt_iff.mp hy).resolve_left (not_lt_of_ge (min_le_right δ 1))
  have hy₁ : rawExcess M R y ≤
      max 0 (max (rawExcess M R y) (dist x y - rawExcess M R x)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hy₂ : dist x y - rawExcess M R x ≤
      max 0 (max (rawExcess M R y) (dist x y - rawExcess M R x)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨y,(hy₁.trans_lt h).trans_le (min_le_left _ _),?_⟩
  linarith [(hy₂.trans_lt h).trans_le (min_le_left δ 1)]

/-- In any model with a complete Hilbert ball, arbitrarily close
approximate witnesses give an actual augmented-ball point. -/
theorem exists_radial_witness (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) [CompleteSpace (M.Carrier (some R))] (x : M.Carrier (some R))
    {δ : ℝ} (hδ : rawExcess M R x < δ) :
    ∃ y : M.Carrier (some R), rawExcess M R y = 0 ∧ dist x y < δ := by
  obtain ⟨y,hy,hd⟩ := BanachBallRadial.exists_zero_near (rawExcess M R)
    (rawExcess_nonneg M R) (rawExcess_continuous M R)
    (fun z ε hε => exists_approximate_radial_witness M hM R z hε) x (sub_pos.mpr hδ)
  exact ⟨y,hy,by linarith⟩

abbrev ModelBall (M : Prestructure language) (R : ℚ≥0) :=
  {x : M.Carrier (some R) // rawExcess M R x = 0}

theorem modelBall_nonempty (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) [CompleteSpace (M.Carrier (some R))] : Nonempty (ModelBall M R) := by
  let x : M.Carrier (some R) := Classical.choice inferInstance
  obtain ⟨y,hy,_⟩ := exists_radial_witness M hM R x (lt_add_one _)
  exact ⟨⟨y,hy⟩⟩

set_option maxHeartbeats 800000 in
theorem penaltyFormula_eval_model {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (M : Prestructure language) (ψ : Formula language (Context.cons (some R) Γ))
    (k : ℕ) (a : M.Assignment Γ) :
    ((penaltyFormula ψ k).realize M a : ℝ) =
      EdgeDistance.penalizedInf (rawExcess M R) (fun x => ψ.realize M (hcons R M x a)) k := by
  rw [penaltyFormula,Formula.realize.eq_def,Set.Icc.coe_iInf zero_le_one]
  unfold EdgeDistance.penalizedInf
  congr 1
  funext x
  change min 1 (max 0 ((ψ.realize M (hcons R M x a) : ℝ) +
    k * max 0 (normScale R * ((liftUnary (normFormula R) (.variable (.ofIndex 0))).realize
      M (hcons R M x a) : ℝ) - (R : ℝ)))) = _
  rw [realize_liftUnary]
  change min 1 (max 0 ((ψ.realize M (hcons R M x a) : ℝ) + k * rawExcess M R x)) = _
  rw [max_eq_right (add_nonneg (ψ.realize M (hcons R M x a)).property.1
    (mul_nonneg (by positivity) (rawExcess_nonneg M R x)))]

theorem restrictedInf_error_model {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (M : Prestructure language) (hM : Theory.Models theory M) [CompleteSpace (M.Carrier (some R))]
    (ψ : Formula language (Context.cons (some R) Γ))
    (k : ℕ) (hk : 0 < k) (a : M.Assignment Γ) :
    let r := ⨅ x : ModelBall M R, (ψ.realize M (hcons R M x.val a) : ℝ)
    0 ≤ r - ((penaltyFormula ψ k).realize M a : ℝ) ∧
      r - ((penaltyFormula ψ k).realize M a : ℝ) ≤ (ψ.modulus (1 / k : ℝ).toNNReal : ℝ) := by
  rw [penaltyFormula_eval_model]
  refine BanachBallRadial.penalty_bounds_of_near (rawExcess M R) (rawExcess_nonneg M R)
    (modelBall_nonempty M hM R) (fun x _ hx => exists_radial_witness M hM R x hx)
    (fun x => ψ.realize M (hcons R M x a)) (fun t => (ψ.modulus t.toNNReal : ℝ)) k hk
    (NNReal.coe_nonneg _) ?_
  intro x y hxy
  have hd : nndist x y ≤ (1 / (k : ℝ)).toNNReal := by
    calc
      nndist x y = (dist x y).toNNReal := by rw [← coe_nndist,Real.toNNReal_coe]
      _ ≤ _ := Real.toNNReal_le_toNNReal hxy
  have hc := (ψ.modulus_controls M (hcons R M x a) (hcons R M y a)).trans
    (ψ.modulus.monotone ((hcons_nndist_le M a x y).trans hd))
  exact_mod_cast hc

/-- One parameter-free auxiliary formula approximates the restricted
infimum in every complete model of the auxiliary theory. -/
theorem restrictedInf_uniform_model {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (ψ : Formula language (Context.cons (some R) Γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Formula language Γ, ∀ (M : Prestructure.{0,0,0,u} language)
      (_hM : Theory.Models theory M) [CompleteSpace (M.Carrier (some R))] (a : M.Assignment Γ),
      |(⨅ x : ModelBall M R, (ψ.realize M (hcons R M x.val a) : ℝ)) -
        (φ.realize M a : ℝ)| < ε := by
  obtain ⟨k,hk,he⟩ := exists_uniform_penalty ψ hε
  refine ⟨penaltyFormula ψ k,fun M hM _ a => ?_⟩
  have h := restrictedInf_error_model M hM ψ k hk a
  rw [abs_of_nonneg h.1]
  exact h.2.trans_lt he

/-- The actual Hilbert distance to the interpreted ball, divided by the
metric bound of the ambient sort. -/
def ballDistance (M : Prestructure language) (R : ℚ≥0) (x : M.Carrier (some R)) : ℝ :=
  Metric.infDist x {y | rawExcess M R y = 0} / IntrinsicFormula.boundary R

private theorem ballDistance_eq_iInf (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) [CompleteSpace (M.Carrier (some R))] (x : M.Carrier (some R)) :
    ballDistance M R x = ⨅ y : ModelBall M R, (normalizedDistance M (some R) x y.val : ℝ) := by
  letI := modelBall_nonempty M hM R
  rw [ballDistance,Metric.infDist_eq_iInf]
  simp_rw [normalizedDistance_coe,NNReal.coe_div,coe_nndist]
  change (⨅ y : ModelBall M R, dist x y.val) / IntrinsicFormula.boundary R =
    ⨅ y : ModelBall M R, dist x y.val / IntrinsicFormula.boundary R
  have hc := IntrinsicFormula.boundary_pos R
  have h₀ : BddBelow (Set.range fun y : ModelBall M R => dist x y.val) :=
    ⟨0,Set.forall_mem_range.mpr fun _ => dist_nonneg⟩
  have h₁ : BddBelow (Set.range fun y : ModelBall M R => dist x y.val / IntrinsicFormula.boundary R) :=
    ⟨0,Set.forall_mem_range.mpr fun _ => div_nonneg dist_nonneg hc.le⟩
  apply le_antisymm
  · exact le_ciInf fun y => div_le_div_of_nonneg_right (ciInf_le h₀ y) hc.le
  · apply (le_div_iff₀ hc).mpr
    exact le_ciInf fun y => (le_div_iff₀ hc).mp (ciInf_le h₁ y)

/-- The actual Hilbert distance to the interpreted ball is uniformly
definable in all complete models of the auxiliary theory. -/
theorem ballDistance_uniform (R : ℚ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Formula language (HUnary R), ∀ (M : Prestructure.{0,0,0,u} language)
      (_hM : Theory.Models theory M) [CompleteSpace (M.Carrier (some R))] (x : M.Carrier (some R)),
      |ballDistance M R x - (φ.realize M (fun _ => x) : ℝ)| < ε := by
  let ψ : Formula language (Context.cons (some R) (HUnary R)) :=
    .distance (.variable (.ofIndex 1) : HTerm _ R) (.variable (.ofIndex 0))
  obtain ⟨φ,hφ⟩ := restrictedInf_uniform_model ψ hε
  refine ⟨φ, fun M hM _ x => ?_⟩
  rw [ballDistance_eq_iInf M hM]
  exact hφ M hM (fun _ => x)

end
end YTheoryNIP.AuxiliaryLanguage
