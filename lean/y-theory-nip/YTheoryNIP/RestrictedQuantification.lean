import YTheoryNIP.IntrinsicMetric
import ContinuousLogic.FormulaContinuity
import ContinuousLogic.Elementary.Universe

/-! Uniform approximation of quantification over the intrinsic zero set. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples Filter Set
open scoped NNReal

noncomputable section

universe u v

/-- A model with complete original metric on the sort where the zero set is defined. -/
structure SecondBallModel where
  model : Structure.{0, 0, 0, u} language
  modelsY : Theory.Models theoryY model.toPrestructure
  complete : @CompleteSpace (model.Carrier (2 : ℚ≥0))
    (model.carrierPseudoMetric (2 : ℚ≥0)).toUniformSpace

/-- A real Banach model carries the required completeness on the closed ball. -/
def SecondBallModel.ofBanach (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hE : Theory.Models theoryY
      (standardRationalBanachBallStructure (E := E)).toPrestructure) : SecondBallModel.{u} where
  model := standardRationalBanachBallStructure (E := E)
  modelsY := hE
  complete := (isClosed_le (continuous_norm : Continuous (fun x : E => ‖x‖))
    continuous_const).completeSpace_coe

abbrev SecondBallModel.pre (M : SecondBallModel) := M.model.toPrestructure

/-- Lift the carriers while retaining the theory and completeness of the second ball. -/
def SecondBallModel.universeLift (M : SecondBallModel.{u}) : SecondBallModel.{max u v} where
  model := M.model.universeLift
  modelsY := (M.pre.universeLiftElementaryEmbedding.models_iff theoryY).mp M.modelsY
  complete := by
    letI := M.complete
    change CompleteSpace (ULift.{v} (M.pre.Carrier (2 : ℚ≥0)))
    infer_instance

/-- The canonical isomorphism to the lifted second-ball model. -/
def SecondBallModel.liftIso (M : SecondBallModel.{u}) :
    Isomorphism M.pre (SecondBallModel.universeLift.{u, v} M).pre :=
  M.pre.universeLiftIsomorphism

abbrev Edge (M : SecondBallModel) :=
  {z : M.pre.Carrier (2 : ℚ≥0) // edgeValue M.pre z = 0}

instance edgeNonempty (M : SecondBallModel) : Nonempty (Edge M) := by
  obtain ⟨x⟩ := M.pre.carrierNonempty (2 : ℚ≥0)
  obtain ⟨e, he, _⟩ := exists_near_edge M.model M.modelsY M.complete x zero_lt_one
  exact ⟨⟨e, he⟩⟩

private theorem edgeNear (M : SecondBallModel) (x : M.pre.Carrier (2 : ℚ≥0)) (δ : ℝ)
    (hx : edgeValue M.pre x < δ) :
    ∃ e, edgeValue M.pre e = 0 ∧ hDist M.pre x e < δ := by
  have h : 0 < δ - edgeValue M.pre x := sub_pos.mpr hx
  obtain ⟨e, he, hh⟩ := exists_near_edge M.model M.modelsY M.complete x h
  exact ⟨e, he, by linarith⟩

def secondCons {k : ℕ} {Γ : Context language k} (M : Prestructure language)
    (z : M.Carrier (2 : ℚ≥0)) (a : M.Assignment Γ) :
    M.Assignment (Context.cons (2 : ℚ≥0) Γ) := Fin.cons z a

/-- The formula for the `n`th penalty approximation. -/
def penaltyFormula {k : ℕ} {Γ : Context language k}
    (ψ : Formula language (Context.cons (2 : ℚ≥0) Γ)) (n : ℕ) : Formula language Γ :=
  let d := applyUnary edgeFormula (.variable (.ofIndex 0))
  let f (v : Fin 2 → TruthValue) := (v 0 : ℝ) + (3 * (n : ℝ)) * (v 1 : ℝ)
  .iInf (2 : ℚ≥0) (composeClamped f (by unfold f; fun_prop) ![ψ, d])

theorem eval_penaltyFormula {k : ℕ} {Γ : Context language k}
    (ψ : Formula language (Context.cons (2 : ℚ≥0) Γ)) (n : ℕ)
    (M : SecondBallModel) (a : M.pre.Assignment Γ) :
    ((penaltyFormula ψ n).realize M.pre a : ℝ) =
      EdgeDistance.penalizedInf (edgeValue M.pre) (fun x => ψ.realize M.pre (secondCons _ x a)) n := by
  unfold penaltyFormula EdgeDistance.penalizedInf
  rw [Formula.realize.eq_def, Set.Icc.coe_iInf zero_le_one]
  congr 1
  funext x
  rw [eval_composeClamped]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_applyUnary]
  change (encode ((ψ.realize M.pre (secondCons M.pre x a) : ℝ) +
    3 * n * (edgeFormula.realize M.pre (fun _ => x) : ℝ)) : ℝ) = _
  rw [eval_edgeFormula M.pre M.modelsY x]
  change min 1 (max 0 ((ψ.realize M.pre (secondCons _ x a) : ℝ) + 3 * n * (edgeValue M.pre x / 3))) = _
  rw [show (3 : ℝ) * n * (edgeValue M.pre x / 3) = n * edgeValue M.pre x by ring]
  have hd : 0 ≤ edgeValue M.pre x := Real.sqrt_nonneg _
  rw [max_eq_right (add_nonneg (ψ.realize M.pre (secondCons M.pre x a)).property.1
    (mul_nonneg (Nat.cast_nonneg n) hd))]

private theorem cons_nndist_le {k : ℕ} {Γ : Context language k}
    (M : Prestructure language) (a : M.Assignment Γ) (z e : M.Carrier (2 : ℚ≥0)) :
    nndist (secondCons _ z a : M.Assignment (Context.cons (2 : ℚ≥0) Γ)) (secondCons _ e a) ≤
      nndist z e := by
  apply nndist_pi_le_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    change nndist (a i) (a i) ≤ nndist z e
    rw [nndist_self]
    exact zero_le _

/-- The uniform penalty error uses the formula modulus for the Banach metric. -/
theorem restrictedInf_error {k : ℕ} {Γ : Context language k}
    (ψ : Formula language (Context.cons (2 : ℚ≥0) Γ))
    (n : ℕ) (hn : 0 < n) (M : SecondBallModel) (a : M.pre.Assignment Γ) :
    let r := ⨅ e : Edge M, (ψ.realize M.pre (secondCons _ e.val a) : ℝ)
    0 ≤ r - ((penaltyFormula ψ n).realize M.pre a : ℝ) ∧
      r - ((penaltyFormula ψ n).realize M.pre a : ℝ) ≤
        (ψ.modulus (Real.sqrt 3 / n).toNNReal : ℝ) := by
  rw [eval_penaltyFormula]
  refine EdgeDistance.penalizedInf_bounds (edgeValue M.pre) (hDist M.pre) dist
    (fun z => ψ.realize M.pre (secondCons M.pre z a))
    (fun x => ψ.modulus x.toNNReal) n hn
    (fun _ => Real.sqrt_nonneg _) (edgeNonempty M) (edgeNear M)
    (fun z e => (hDist_laws M.pre M.modelsY z e e).2.2.2.2) (NNReal.coe_nonneg _) ?_
  intro z e hze
  have hd : nndist z e ≤ (Real.sqrt 3 / n).toNNReal := by
    calc
      nndist z e = (dist z e).toNNReal := by
        rw [← coe_nndist]
        exact Real.toNNReal_coe.symm
      _ ≤ _ := Real.toNNReal_le_toNNReal hze
  have hc := (ψ.modulus_controls M.pre (secondCons _ z a) (secondCons _ e a)).trans
    (ψ.modulus.monotone ((cons_nndist_le M.pre a z e).trans hd))
  exact_mod_cast hc

/-- Uniform approximation by a pure formula for the infimum of a formula
over the intrinsic zero set, with one choice of formula for all models. -/
theorem restrictedInf_uniform {k : ℕ} {Γ : Context language k}
    (ψ : Formula language (Context.cons (2 : ℚ≥0) Γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Formula language Γ, ∀ (M : SecondBallModel) (a : M.pre.Assignment Γ),
      |(⨅ e : Edge M, (ψ.realize M.pre (secondCons _ e.val a) : ℝ)) -
        (φ.realize M.pre a : ℝ)| < ε := by
  have h₁ : Tendsto (fun n : ℕ => Real.sqrt 3 / n) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h₂ : Tendsto (fun n : ℕ => (Real.sqrt 3 / n).toNNReal) atTop (nhds 0) := by
    simpa using continuous_real_toNNReal.continuousAt.tendsto.comp h₁
  have hlim : Tendsto (fun n : ℕ => (ψ.modulus (Real.sqrt 3 / n).toNNReal : ℝ)) atTop
      (nhds 0) := by
    exact continuous_subtype_val.continuousAt.tendsto.comp (ψ.modulus.tendsto_zero.comp h₂)
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually_lt_const hε)).exists
  refine ⟨penaltyFormula ψ n, fun M a => ?_⟩
  have h := restrictedInf_error ψ n hn M a
  rw [abs_of_nonneg h.1]
  exact h.2.trans_lt he

/-- Uniform definability over the theory by parameter-free formulas in the
given context. -/
def UniformlyDefinable {k : ℕ} {Γ : Context language k}
    (P : (M : SecondBallModel.{u}) → M.pre.Assignment Γ → TruthValue) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : Formula language Γ,
    ∀ M a, |(P M a : ℝ) - (φ.realize M.pre a : ℝ)| < ε

/-- Uniform definability is preserved by the restricted infimum. -/
theorem uniformlyDefinable_restrictedInf {k : ℕ} {Γ : Context language k}
    (P : (M : SecondBallModel.{u}) → M.pre.Assignment (Context.cons (2 : ℚ≥0) Γ) →
      TruthValue) (hP : UniformlyDefinable P) :
    UniformlyDefinable (fun M a => ⨅ e : Edge M, P M (secondCons _ e.val a)) := by
  intro ε hε
  have hh : 0 < ε / 2 := by positivity
  obtain ⟨ψ, hψ⟩ := hP (ε / 2) hh
  obtain ⟨φ, hφ⟩ := restrictedInf_uniform ψ hh
  refine ⟨φ, fun M a => ?_⟩
  have h := abs_coe_iInf_sub_coe_iInf_le (fun e : Edge M => P M (secondCons _ e.val a))
    (fun e : Edge M => ψ.realize M.pre (secondCons _ e.val a))
    (fun e => (hψ M (secondCons _ e.val a)).le)
  have h' := hφ M a
  rw [← Set.Icc.coe_iInf zero_le_one] at h'
  calc
    _ ≤ |(↑(⨅ e : Edge M, P M (secondCons _ e.val a)) : ℝ) -
          (↑(⨅ e : Edge M, ψ.realize M.pre (secondCons _ e.val a)) : ℝ)| +
        |(↑(⨅ e : Edge M, ψ.realize M.pre (secondCons _ e.val a)) : ℝ) -
          (φ.realize M.pre a : ℝ)| := abs_sub_le _ _ _
    _ < _ := by linarith

def flip (t : TruthValue) : TruthValue :=
  ⟨1 - (t : ℝ), sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩

private def flipIso : TruthValue ≃o TruthValueᵒᵈ where
  toFun := flip
  invFun := flip
  left_inv x := by apply Subtype.ext; change 1 - (1 - (x : ℝ)) = _; ring
  right_inv x := by
    change flip (flip (OrderDual.ofDual x)) = OrderDual.ofDual x
    apply Subtype.ext
    change 1 - (1 - ((OrderDual.ofDual x : TruthValue) : ℝ)) = _
    ring
  map_rel_iff' := by
    intro a b
    change 1 - (b : ℝ) ≤ 1 - (a : ℝ) ↔ (a : ℝ) ≤ (b : ℝ)
    constructor <;> intro h <;> linarith

theorem uniformlyDefinable_flip {k : ℕ} {Γ : Context language k}
    (P : (M : SecondBallModel.{u}) → M.pre.Assignment Γ → TruthValue)
    (hP : UniformlyDefinable P) : UniformlyDefinable (fun M a => flip (P M a)) := by
  intro ε hε
  obtain ⟨φ, hφ⟩ := hP ε hε
  refine ⟨complement φ, fun M a => ?_⟩
  rw [eval_complement]
  change |(1 - (P M a : ℝ)) - (1 - (φ.realize M.pre a : ℝ))| < ε
  rw [show (1 - (P M a : ℝ)) - (1 - (φ.realize M.pre a : ℝ)) =
    -((P M a : ℝ) - (φ.realize M.pre a : ℝ)) by ring, abs_neg]
  exact hφ M a

/-- Uniform definability is preserved by the restricted supremum through
complementation. -/
theorem uniformlyDefinable_restrictedSup {k : ℕ} {Γ : Context language k}
    (P : (M : SecondBallModel.{u}) → M.pre.Assignment (Context.cons (2 : ℚ≥0) Γ) →
      TruthValue) (hP : UniformlyDefinable P) :
    UniformlyDefinable (fun M a => ⨆ e : Edge M, P M (secondCons _ e.val a)) := by
  have h := uniformlyDefinable_flip _ (uniformlyDefinable_restrictedInf _
    (uniformlyDefinable_flip P hP))
  have heq : (fun (M : SecondBallModel.{u}) (a : M.pre.Assignment Γ) =>
      flip (⨅ e : Edge M, flip (P M (secondCons _ e.val a)))) =
      (fun M a => ⨆ e : Edge M, P M (secondCons _ e.val a)) := by
    funext M a
    have he := flipIso.map_iSup (fun e : Edge M => P M (secondCons _ e.val a))
    exact (congrArg flip he).symm.trans (flipIso.left_inv _)
  rwa [heq] at h

theorem uniformlyDefinable_formula {k : ℕ} {Γ : Context language k}
    (φ : Formula language Γ) :
    UniformlyDefinable (fun (M : SecondBallModel.{u}) a => φ.realize M.pre a) := by
  intro ε hε
  exact ⟨φ, fun _ _ => by simpa using hε⟩

/-- Every elementary embedding preserves predicates given by uniform pure
formula approximations. -/
theorem uniformlyDefinable_map {k : ℕ} {Γ : Context language k}
    (P : (M : SecondBallModel.{u}) → M.pre.Assignment Γ → TruthValue)
    (hP : UniformlyDefinable P) {M N : SecondBallModel.{u}}
    (f : ElementaryEmbedding M.pre N.pre) (a : M.pre.Assignment Γ) :
    P M a = P N (f.toEmbedding.mapAssignment a) := by
  apply Subtype.ext
  have h : |(P M a : ℝ) - (P N (f.toEmbedding.mapAssignment a) : ℝ)| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨φ, hφ⟩ := hP (ε / 2) (by positivity)
    have h₁ := hφ M a
    have h₂ := hφ N (f.toEmbedding.mapAssignment a)
    rw [← f.map_formula φ a] at h₂
    have h₃ := abs_sub_le (P M a : ℝ) (φ.realize M.pre a : ℝ)
      (P N (f.toEmbedding.mapAssignment a) : ℝ)
    rw [abs_sub_comm (φ.realize M.pre a : ℝ)] at h₃
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp h)

/-- A uniformly definable sentence has the same value in all the models. -/
theorem uniformlyDefinable_sentenceValue
    (P : (M : SecondBallModel.{u}) → M.pre.Assignment (Context.empty language) → TruthValue)
    (hP : UniformlyDefinable P) (M N : SecondBallModel.{u}) :
    P M (fun i => i.elim0) = P N (fun i => i.elim0) := by
  apply Subtype.ext
  have h : |(P M (fun i => i.elim0) : ℝ) - (P N (fun i => i.elim0) : ℝ)| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨φ, hφ⟩ := hP (ε / 2) (by positivity)
    let a : M.pre.Assignment (Context.empty language) := fun i => i.elim0
    let b : N.pre.Assignment (Context.empty language) := fun i => i.elim0
    have h₁ := hφ M a
    have h₂ := hφ N b
    have he : φ.realize M.pre a = φ.realize N.pre b :=
      (sentenceValue_eq_of_models M.pre M.modelsY φ).symm.trans
        (sentenceValue_eq_of_models N.pre N.modelsY φ)
    rw [← he] at h₂
    have h₃ := abs_sub_le (P M a : ℝ) (φ.realize M.pre a : ℝ) (P N b : ℝ)
    rw [abs_sub_comm (φ.realize M.pre a : ℝ)] at h₃
    change |(P M a : ℝ) - (P N b : ℝ)| ≤ _
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp h)

/-- An elementary map takes an intrinsic signed vector to an intrinsic
signed vector. -/
def mapEdge {M : SecondBallModel.{u}} {N : SecondBallModel.{v}} (f : ElementaryEmbedding M.pre N.pre)
    (e : Edge M) : Edge N :=
  ⟨f.toEmbedding.toFun (2 : ℚ≥0) e.val, by
    have he := f.map_formula edgeFormula (fun _ => e.val)
    have hn : (edgeFormula.realize N.pre (fun _ =>
        f.toEmbedding.toFun (2 : ℚ≥0) e.val) : ℝ) = 0 := by
      rw [← show (edgeFormula.realize M.pre (fun _ => e.val) : ℝ) =
        (edgeFormula.realize N.pre (fun _ =>
          f.toEmbedding.toFun (2 : ℚ≥0) e.val) : ℝ) from congrArg Subtype.val he]
      rw [eval_edgeFormula M.pre M.modelsY, e.property, zero_div]
    rw [eval_edgeFormula N.pre N.modelsY] at hn
    linarith⟩

theorem mapEdge_surjective {M : SecondBallModel.{u}} {N : SecondBallModel.{v}}
    (f : Isomorphism M.pre N.pre) :
    Function.Surjective (mapEdge (ElementaryEmbedding.ofIsomorphism f)) := by
  intro e
  refine ⟨mapEdge (ElementaryEmbedding.ofIsomorphism f.symm) e, Subtype.ext ?_⟩
  exact (f.toEquiv (2 : ℚ≥0)).apply_symm_apply e.val

/-- The normalized Banach distance from a point of `B₂` to the zero set is
uniformly definable. The metric atom supplies the Banach distance divided
by the language's diameter bound for this sort. -/
theorem uniformlyDefinable_banachDistance :
    UniformlyDefinable (Γ := fun _ : Fin 1 => (2 : ℚ≥0))
      (fun (M : SecondBallModel.{u}) a =>
        ⨅ e : Edge M, normalizedDistance M.pre (2 : ℚ≥0) e.val (a 0)) := by
  let φ : Formula language (Context.cons (2 : ℚ≥0) (fun _ : Fin 1 => (2 : ℚ≥0))) :=
    .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
  exact uniformlyDefinable_restrictedInf _ (uniformlyDefinable_formula φ)

end
end YTheoryNIP.IntrinsicFormula
