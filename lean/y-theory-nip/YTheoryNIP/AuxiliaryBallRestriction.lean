import YTheoryNIP.AuxiliaryNorm
import ContinuousLogic.FormulaContinuity
import YTheoryNIP.RestrictedQuantification

/-! Uniform restriction to the augmented-norm balls in the auxiliary language. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula Filter
open scoped NNReal Topology

noncomputable section

universe u

variable {I H : Type u} [Nonempty I] [LT I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The interpreted ball, viewed as the zero set in the Hilbert ball. -/
abbrev ZeroBall (A : Axes I H) (R : ℚ≥0) :=
  {x : RationalNormBall H R // BanachBallRadial.excess (q A) (R : ℝ) x.val = 0}

instance zeroBall_nonempty (A : Axes I H) (R : ℚ≥0) : Nonempty (ZeroBall A R) :=
  ⟨⟨rationalBallZero (E := H) R,
    (BanachBallRadial.excess_eq_zero_iff (q A) _ _).mpr
      (by change augmentedSeminorm (q A) 0 ≤ (R : ℝ); rw [map_zero]; positivity)⟩⟩

/-- The zero-set representation and the actual rational Banach-ball
representation agree on their underlying vectors. -/
def ballEquiv (A : Axes I H) (R : ℚ≥0) :
    RationalNormBall (Interpreted A) R ≃ ZeroBall A R where
  toFun x := ⟨⟨x.val.val,(norm_le_augmentedNorm (q A) _).trans x.property⟩,
    (BanachBallRadial.excess_eq_zero_iff (q A) _ _).mpr x.property⟩
  invFun x := ⟨⟨x.val.val⟩,(BanachBallRadial.excess_eq_zero_iff (q A) _ _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def hcons {n : ℕ} {Γ : Context language n} (R : ℚ≥0)
    (M : Prestructure language) (x : M.Carrier (some R)) (a : M.Assignment Γ) :
    M.Assignment (Context.cons (some R) Γ) := Fin.cons x a

private def unarySubstitution {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (t : HTerm Γ R) : Term.Substitution (HUnary R) Γ
  | _, .ofIndex _ => t

def liftUnary {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (φ : Formula language (HUnary R)) (t : HTerm Γ R) : Formula language Γ :=
  φ.substitute (unarySubstitution t)

theorem realize_liftUnary {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (φ : Formula language (HUnary R)) (t : HTerm Γ R)
    (M : Prestructure language) (a : M.Assignment Γ) :
    (liftUnary φ t).realize M a = φ.realize M (fun _ => t.realize M a) := by
  rw [liftUnary,Formula.realize_substitute]
  rfl

private def excessExpression (R : ℚ≥0) (v : Fin 1 → TruthValue) : ℝ :=
  max 0 (normScale R * (v 0 : ℝ) - (R : ℝ)) / normScale R

/-- A formula whose zero set is the interpreted augmented-norm ball. -/
def excessFormula (R : ℚ≥0) : Formula language (HUnary R) :=
  .connective (Connective.ofContinuous (IntrinsicFormula.encode ∘ excessExpression R)
    (IntrinsicFormula.continuous_encode.comp (by unfold excessExpression; fun_prop)))
    (fun _ => normFormula R)

theorem excessFormula_eval (A : Axes I H) (R : ℚ≥0) (x : RationalNormBall H R) :
    ((excessFormula R).realize (standard A).toPrestructure (fun _ => x) : ℝ) =
      BanachBallRadial.excess (q A) (R : ℝ) x.val / normScale R := by
  rw [excessFormula,Formula.realize.eq_def]
  change min 1 (max 0 (max 0 (normScale R *
    ((normFormula R).realize (standard A).toPrestructure (fun _ => x) : ℝ) - (R : ℝ)) /
      normScale R)) = _
  rw [normFormula_eval, mul_div_cancel₀ _ (normScale_pos R).ne']
  have h : BanachBallRadial.excess (q A) (R : ℝ) x.val ≤ normScale R := by
    apply max_le (normScale_pos R).le
    have hn := (augmented_upper A _).trans
      (mul_le_mul_of_nonneg_left x.property (by norm_num : (0 : ℝ) ≤ 3))
    unfold normScale
    linarith [show 0 ≤ (R : ℝ) by positivity]
  change min 1 (max 0 (BanachBallRadial.excess (q A) (R : ℝ) x.val / normScale R)) = _
  have hnon : 0 ≤ BanachBallRadial.excess (q A) (R : ℝ) x.val := le_max_left _ _
  rw [max_eq_right (div_nonneg hnon (normScale_pos R).le),
    min_eq_right ((div_le_one₀ (normScale_pos R)).mpr h)]

private def penaltyExpression (R : ℚ≥0) (k : ℕ) (v : Fin 2 → TruthValue) : ℝ :=
  (v 0 : ℝ) + k * max 0 (normScale R * (v 1 : ℝ) - (R : ℝ))

/-- The manuscript's (k)-penalty for a bounded formula with one additional
free Hilbert-ball variable. -/
def penaltyFormula {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (ψ : Formula language (Context.cons (some R) Γ)) (k : ℕ) : Formula language Γ :=
  .iInf (some R) (.connective
    (Connective.ofContinuous (IntrinsicFormula.encode ∘ penaltyExpression R k)
      (IntrinsicFormula.continuous_encode.comp (by unfold penaltyExpression; fun_prop)))
    ![ψ,liftUnary (normFormula R) (.variable (.ofIndex 0))])

set_option maxHeartbeats 1000000 in
theorem penaltyFormula_eval {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (A : Axes I H) (ψ : Formula language (Context.cons (some R) Γ))
    (k : ℕ) (a : (standard A).toPrestructure.Assignment Γ) :
    ((penaltyFormula ψ k).realize (standard A).toPrestructure a : ℝ) =
      EdgeDistance.penalizedInf (fun x : RationalNormBall H R =>
        BanachBallRadial.excess (q A) (R : ℝ) x.val)
        (fun x => ψ.realize (standard A).toPrestructure (hcons R (standard A).toPrestructure x a)) k := by
  rw [penaltyFormula, Formula.realize.eq_def, Set.Icc.coe_iInf zero_le_one]
  unfold EdgeDistance.penalizedInf
  congr 1
  funext x
  change min 1 (max 0 ((ψ.realize (standard A).toPrestructure (hcons R (standard A).toPrestructure x a) : ℝ) +
    k * max 0 (normScale R * ((liftUnary (normFormula R) (.variable (.ofIndex 0))).realize
      (standard A).toPrestructure (hcons R (standard A).toPrestructure x a) : ℝ) - (R : ℝ)))) = _
  rw [realize_liftUnary]
  change min 1 (max 0 ((ψ.realize (standard A).toPrestructure (hcons R (standard A).toPrestructure x a) : ℝ) +
    k * max 0 (normScale R * ((normFormula R).realize
      (standard A).toPrestructure (fun _ => x) : ℝ) - (R : ℝ)))) = _
  rw [normFormula_eval, mul_div_cancel₀ _ (normScale_pos R).ne']
  rw [max_eq_right (add_nonneg (ψ.realize (standard A).toPrestructure
    (hcons R (standard A).toPrestructure x a)).property.1 (mul_nonneg (by positivity) (le_max_left _ _)))]
  rfl

theorem hcons_nndist_le {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (M : Prestructure language) (a : M.Assignment Γ) (x y : M.Carrier (some R)) :
    nndist (hcons R M x a) (hcons R M y a) ≤ nndist x y := by
  apply nndist_pi_le_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    change nndist (a i) (a i) ≤ nndist x y
    rw [nndist_self]
    exact zero_le _

theorem restrictedInf_error {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (A : Axes I H) (ψ : Formula language (Context.cons (some R) Γ))
    (k : ℕ) (hk : 0 < k) (a : (standard A).toPrestructure.Assignment Γ) :
    let r := ⨅ x : ZeroBall A R, (ψ.realize (standard A).toPrestructure (hcons R (standard A).toPrestructure x.val a) : ℝ)
    0 ≤ r - ((penaltyFormula ψ k).realize (standard A).toPrestructure a : ℝ) ∧
      r - ((penaltyFormula ψ k).realize (standard A).toPrestructure a : ℝ) ≤
        (ψ.modulus (1 / k : ℝ).toNNReal : ℝ) := by
  rw [penaltyFormula_eval]
  refine BanachBallRadial.penalty_bounds (q A) (show 0 ≤ (R : ℝ) by positivity)
    (fun x => ψ.realize (standard A).toPrestructure (hcons R (standard A).toPrestructure x a))
    (fun t => (ψ.modulus t.toNNReal : ℝ)) k hk (NNReal.coe_nonneg _) ?_
  intro x y hxy
  have hd : nndist x y ≤ (1 / (k : ℝ)).toNNReal := by
    calc
      nndist x y = (dist x y).toNNReal := by rw [← coe_nndist, Real.toNNReal_coe]
      _ ≤ _ := Real.toNNReal_le_toNNReal hxy
  have hc := (ψ.modulus_controls (standard A).toPrestructure (hcons R (standard A).toPrestructure x a) (hcons R (standard A).toPrestructure y a)).trans
    (ψ.modulus.monotone ((hcons_nndist_le (standard A).toPrestructure a x y).trans hd))
  exact_mod_cast hc

/-- A penalty parameter works simultaneously for every standard presentation
and every tuple in the given auxiliary context. -/
theorem exists_uniform_penalty {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (ψ : Formula language (Context.cons (some R) Γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ (ψ.modulus (1 / (k : ℝ)).toNNReal : ℝ) < ε := by
  have h₁ : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h₂ : Tendsto (fun k : ℕ => (1 / (k : ℝ)).toNNReal) atTop (𝓝 0) := by
    simpa using continuous_real_toNNReal.continuousAt.tendsto.comp h₁
  have hlim : Tendsto (fun k : ℕ => (ψ.modulus (1 / (k : ℝ)).toNNReal : ℝ)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp (ψ.modulus.tendsto_zero.comp h₂)
  exact ((eventually_gt_atTop (0 : ℕ)).and (hlim.eventually_lt_const hε)).exists

end
end YTheoryNIP.AuxiliaryLanguage
