import YTheoryNIP.SignedFirstRow
import YTheoryNIP.RecoveredBanach

/-! Restricted infima and the two distance predicates for the signed first row. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples
open scoped NNReal Classical FirstOrder

noncomputable section

universe u

private abbrev unaryContext (R : ℚ≥0) : Context language 1 := fun _ => R

private def infSelector : Connective 2 :=
  Connective.ofContinuous (fun v => max (flip (v 0)) (v 1)) (by
    have h : Continuous flip := by
      apply Continuous.subtype_mk
      fun_prop
    exact (h.comp (continuous_apply 0)).max (continuous_apply 1))

/-- On each edge the infimum gate returns the predicate on the first row
and one off the row. Thus the infimum over all edges is the restricted infimum. -/
theorem signedFirstRowInf_eq {k : ℕ} {Γ : Context language k}
    (P : BanachPredicate.{u} (Context.cons (2 : ℚ≥0) Γ)) (M : SecondBallModel.{u})
    (a : M.pre.Assignment Γ) :
    (⨅ e : SignedFirstRow M, P M (secondCons M.pre e.val.val a)) =
      ⨅ e : Edge M, max
        (flip (signedFirstRowPredicate (.variable (.ofIndex 0)) M (secondCons M.pre e.val a)))
        (P M (secondCons M.pre e.val a)) := by
  let χ : Edge M → TruthValue := fun e =>
    signedFirstRowPredicate (.variable (.ofIndex 0)) M (secondCons M.pre e.val a)
  let Q : Edge M → TruthValue := fun e => P M (secondCons M.pre e.val a)
  have onRow (e : Edge M) (he : CellGraph.thetaFirstRow.Realize ![classOfEdge M e]) :
      max (flip (χ e)) (Q e) = Q e := by
    rw [show χ e = falseValue from
      (signedFirstRowPredicate_on_edge _ M _ e rfl).trans (if_pos he)]
    rw [show flip falseValue = ⊥ by apply Subtype.ext; norm_num [flip, falseValue] ]
    exact max_eq_right bot_le
  change (⨅ e : SignedFirstRow M, Q e.val) = ⨅ e : Edge M, max (flip (χ e)) (Q e)
  apply le_antisymm
  · apply le_iInf
    intro e
    by_cases he : CellGraph.thetaFirstRow.Realize ![classOfEdge M e]
    · rw [onRow e he]
      exact iInf_le (fun e : SignedFirstRow M => Q e.val) ⟨e,he⟩
    · rw [show χ e = trueValue from
        (signedFirstRowPredicate_on_edge _ M _ e rfl).trans (if_neg he)]
      rw [show flip trueValue = ⊤ by apply Subtype.ext; norm_num [flip, trueValue] ]
      exact le_top.trans (le_max_left _ _)
  · apply le_iInf
    intro e
    exact (iInf_le (fun e : Edge M => max (flip (χ e)) (Q e)) e.val).trans_eq
      (onRow e.val e.property)

/-- Quantification by infimum over the signed first row is uniformly
definable, with all other free variables in their original sorts. -/
theorem uniformlyDefinable_signedFirstRowInf {k : ℕ} {Γ : Context language k}
    (P : BanachPredicate.{u} (Context.cons (2 : ℚ≥0) Γ)) (hP : UniformlyDefinable.{u} P) :
    UniformlyDefinable.{u} (fun M a => ⨅ e : SignedFirstRow M,
      P M (secondCons M.pre e.val.val a)) := by
  let Q : Fin 2 → BanachPredicate.{u} (Context.cons (2 : ℚ≥0) Γ) :=
    ![signedFirstRowPredicate (.variable (.ofIndex 0)), P]
  have hQ : ∀ i, UniformlyDefinable.{u} (Q i) := by
    intro i
    fin_cases i
    · exact signedFirstRowPredicate_definable _
    · exact hP
  have h := uniformlyDefinable_restrictedInf _ (uniformlyDefinable_connective infSelector Q hQ)
  convert h using 1
  funext M a
  exact signedFirstRowInf_eq P M a

private def nonemptySentence : OrderRelativization.orderLanguage.Sentence :=
  FirstOrder.Language.BoundedFormula.ex (.imp .falsum .falsum)

private theorem models_nonempty_iff {A : Type*}
    [OrderRelativization.orderLanguage.Structure A] :
    A ⊨ nonemptySentence ↔ Nonempty A := by
  unfold nonemptySentence FirstOrder.Language.Sentence.Realize FirstOrder.Language.Formula.Realize
  rw [FirstOrder.Language.BoundedFormula.realize_ex]
  simp only [FirstOrder.Language.BoundedFormula.Realize, imp_self, exists_true_iff_nonempty]

/-- Nonemptiness is transferred from the complete theory of the interpreted order. -/
instance signedFirstRowNonempty (M : SecondBallModel.{u}) : Nonempty (SignedFirstRow M) := by
  have hnat : ℕ ⊨ nonemptySentence := models_nonempty_iff.mpr inferInstance
  have hord := (interpretedOrder_sentence_iff M nonemptySentence).mpr hnat
  obtain ⟨p⟩ := models_nonempty_iff.mp hord
  obtain ⟨e, he⟩ := Quotient.exists_rep p.val
  refine ⟨⟨e, ?_⟩⟩
  have hclass : classOfEdge M e = p.val := he
  rw [hclass]
  exact p.property

/-- The intrinsic mixed-sort Hilbert distance. The difference is in the
positive-radius sort B_(R+2), including when R = 0. -/
def firstRowHilbertPairDist (M : Prestructure language) (R : ℚ≥0)
    (x : M.Carrier R) (e : M.Carrier (2 : ℚ≥0)) : ℝ :=
  hilbertDifferenceValue M R 2 (Fin.cons x (fun _ => e))

private theorem firstRowHilbertPairDist_normValue (M : Prestructure language) (R : ℚ≥0)
    (a : M.Assignment (pairContext R 2)) :
    firstRowHilbertPairDist M R (a 0) (a 1) =
      hilbertNormValue M (R+2) ((minusTerm R 2).realize M a) := by
  have h : (Fin.cons (a 0) (fun _ => a 1) : M.Assignment (pairContext R 2)) = a := by
    funext i
    fin_cases i <;> rfl
  rw [firstRowHilbertPairDist, h, hilbertDifferenceValue, minusSquareFormula, eval_applyUnary]
  rfl

private def hilbertDifferenceNormFormula (R : ℚ≥0) : Formula language (pairContext R 2) :=
  applyUnary (hilbertNormFormula (R+2)) (minusTerm R 2)

private theorem eval_hilbertDifferenceNormFormula (M : Prestructure language) (hM : Theory.Models theoryY M)
    (R : ℚ≥0) (a : M.Assignment (pairContext R 2)) :
    (hilbertDifferenceNormFormula R |>.realize M a : ℝ) =
      firstRowHilbertPairDist M R (a 0) (a 1) / ((R : ℝ)+3) := by
  rw [hilbertDifferenceNormFormula, eval_applyUnary, eval_hilbertNormFormula M hM _ (by positivity),
    firstRowHilbertPairDist_normValue]
  push_cast
  ring_nf

private def edgeHilbertBound (R : ℚ≥0) : Formula language (pairContext R 2) :=
  composeClamped (fun v : Fin 2 → TruthValue => ((R : ℝ)+3) * (v 0 : ℝ) - (R : ℝ) - 3 * (v 1 : ℝ))
    (by fun_prop) ![hilbertDifferenceNormFormula R,
      applyUnary (hilbertNormFormula 2) (.variable (.ofIndex 1))]

private theorem edgeHilbertBound_eq_zero (M : Prestructure language) (hM : Theory.Models theoryY M)
    (R : ℚ≥0) (a : M.Assignment (pairContext R 2)) :
    (edgeHilbertBound R).realize M a = trueValue ↔
      firstRowHilbertPairDist M R (a 0) (a 1) ≤ (R : ℝ) + hilbertNormValue M 2 (a 1) := by
  rw [edgeHilbertBound, eval_composeClamped, encode_eq_trueValue_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_hilbertDifferenceNormFormula M hM, eval_applyUnary, Term.realize,
    eval_hilbertNormFormula M hM 2 (by norm_num)]
  have hR : ((R : ℝ)+3) ≠ 0 := ne_of_gt (by positivity)
  rw [mul_div_cancel₀ _ hR]
  norm_num only [NNRat.cast_ofNat]
  constructor <;> intro h <;> linarith

/-- The edge distance bound R+1 used in the manuscript's separator. -/
theorem firstRowHilbertPairDist_le (M : SecondBallModel.{u}) (R : ℚ≥0)
    (x : M.pre.Carrier R) (e : Edge M) :
    firstRowHilbertPairDist M.pre R x e.val ≤ (R : ℝ)+1 := by
  let a : M.pre.Assignment (pairContext R 2) := Fin.cons x (fun _ => e.val)
  have ht := (edgeHilbertBound_eq_zero M.pre M.modelsY R a).mp
    (transfer_zero M.pre M.modelsY (edgeHilbertBound R) (by
      intro b
      apply (edgeHilbertBound_eq_zero concreteY (Theory.models_completeTheory concreteY) R b).mpr
      have hb : (Fin.cons (b 0) (fun _ => b 1) : concreteY.Assignment (pairContext R 2)) = b := by
        funext i
        fin_cases i <;> rfl
      rw [firstRowHilbertPairDist,hb,hilbertDifferenceValue_Y _ _ (by positivity),
        hilbertNormValue_Y _ (by norm_num)]
      have h : ‖(b 0).val.toHilbert‖ ≤ (R : ℝ) :=
        (NormFormula.HalfGraph.Y.hilbert_norm_le_norm (b 0).val).trans (b 0).property
      exact (norm_sub_le _ _).trans (add_le_add_left h _)) a)
  change firstRowHilbertPairDist M.pre R x e.val ≤ (R : ℝ)+hilbertNormValue M.pre 2 e.val at ht
  rwa [unit_of_edge_zero M.pre M.modelsY e.val e.property] at ht

/-- The unnormalized intrinsic Hilbert infimum from the manuscript. -/
def signedFirstRowHilbertDistance (M : SecondBallModel.{u}) (R : ℚ≥0) (x : M.pre.Carrier R) : ℝ :=
  ⨅ e : SignedFirstRow M, firstRowHilbertPairDist M.pre R x e.val.val

theorem signedFirstRowHilbertDistance_eq_penalty (M : SecondBallModel.{u}) (R : ℚ≥0) (x : M.pre.Carrier R) :
    signedFirstRowHilbertDistance M R x =
      ⨅ e : Edge M, firstRowHilbertPairDist M.pre R x e.val +
        ((R : ℝ)+2) * (1 - (signedFirstRowPredicate
          (.variable (.ofIndex 0) : BallTerm (unaryContext 2) 2) M (fun _ => e.val) : ℝ)) := by
  let d (e : Edge M) := firstRowHilbertPairDist M.pre R x e.val
  let p (e : Edge M) := d e + ((R : ℝ)+2) * (1 - (signedFirstRowPredicate
    (.variable (.ofIndex 0) : BallTerm (unaryContext 2) 2) M (fun _ => e.val) : ℝ))
  have hnon (e : Edge M) : 0 ≤ d e := Real.sqrt_nonneg _
  have hp : BddBelow (Set.range p) := ⟨0, by
    rintro _ ⟨e, rfl⟩
    exact add_nonneg (hnon e) (mul_nonneg (by positivity) (sub_nonneg.mpr
      (signedFirstRowPredicate _ M (fun _ : Fin 1 => e.val)).property.2))⟩
  have hd : BddBelow (Set.range fun e : SignedFirstRow M => d e.val) := ⟨0, by
    rintro _ ⟨e, rfl⟩
    exact hnon e.val⟩
  have htag (e : Edge M) :
      signedFirstRowPredicate (.variable (.ofIndex 0) : BallTerm (unaryContext 2) 2) M (fun _ => e.val) =
        bit (CellGraph.thetaFirstRow.Realize ![classOfEdge M e]) :=
    signedFirstRowPredicate_on_edge _ M _ e rfl
  have hrow (e : SignedFirstRow M) : p e.val = d e.val := by
    dsimp only [p]
    rw [htag,bit,if_pos e.property,falseValue_coe,sub_self,mul_zero,add_zero]
  change (⨅ e : SignedFirstRow M, d e.val) = ⨅ e : Edge M, p e
  apply le_antisymm
  · apply le_ciInf
    intro e
    by_cases he : CellGraph.thetaFirstRow.Realize ![classOfEdge M e]
    · exact (ciInf_le hd ⟨e,he⟩).trans_eq (hrow ⟨e,he⟩).symm
    · obtain ⟨z⟩ := signedFirstRowNonempty M
      have h₁ := (ciInf_le hd z).trans (firstRowHilbertPairDist_le M R x z.val)
      have h₂ : (R : ℝ)+2 ≤ p e := by
        dsimp only [p]
        rw [htag,bit,if_neg he,trueValue_coe,sub_zero,mul_one]
        exact le_add_of_nonneg_left (hnon _)
      exact h₁.trans (by linarith)
  · apply le_ciInf
    intro e
    exact (ciInf_le hp e.val).trans_eq (hrow e)

private abbrev rowContext (R : ℚ≥0) := Context.cons (2 : ℚ≥0) (unaryContext R)

private def swapForRow (R : ℚ≥0) : Term.Substitution (pairContext R 2) (rowContext R)
  | _, .ofIndex i => Fin.cases (.variable (.ofIndex 1))
      (fun j => Fin.cases (.variable (.ofIndex 0)) (fun k => k.elim0) j) i

private def hilbertRowBody (R : ℚ≥0) : Formula language (rowContext R) :=
  (hilbertDifferenceNormFormula R).substitute (swapForRow R)

private theorem eval_hilbertRowBody (M : SecondBallModel.{u}) (R : ℚ≥0)
    (x : M.pre.Carrier R) (e : M.pre.Carrier (2 : ℚ≥0)) :
    ((hilbertRowBody R).realize M.pre (secondCons M.pre e (fun _ => x)) : ℝ) =
      firstRowHilbertPairDist M.pre R x e / ((R : ℝ)+3) := by
  rw [hilbertRowBody, Formula.realize_substitute]
  exact eval_hilbertDifferenceNormFormula M.pre M.modelsY R _

private theorem mul_coe_iInf {ι : Type*} [Nonempty ι] (f : ι → TruthValue)
    {c : ℝ} (hc : 0 < c) :
    c * ((⨅ i, f i : TruthValue) : ℝ) = ⨅ i, c * (f i : ℝ) := by
  rw [Set.Icc.coe_iInf zero_le_one]
  have hf : BddBelow (Set.range fun i => (f i : ℝ)) := ⟨0, by
    rintro _ ⟨i, rfl⟩
    exact (f i).property.1⟩
  have hg : BddBelow (Set.range fun i => c * (f i : ℝ)) := ⟨0, by
    rintro _ ⟨i, rfl⟩
    exact mul_nonneg hc.le (f i).property.1⟩
  apply le_antisymm
  · exact le_ciInf fun i => mul_le_mul_of_nonneg_left (ciInf_le hf i) hc.le
  · rw [mul_comm c]
    apply (div_le_iff₀ hc).mp
    exact le_ciInf fun i => (div_le_iff₀ hc).mpr (by simpa [mul_comm] using ciInf_le hg i)

/-- The Hilbert distance divided by R+3, as a predicate on the original ball sort. -/
def signedFirstRowHilbertDistancePredicate (R : ℚ≥0) : BanachPredicate.{u} (unaryContext R) :=
  fun M a => ⨅ e : SignedFirstRow M,
    (hilbertRowBody R).realize M.pre (secondCons M.pre e.val.val a)

theorem uniformlyDefinable_signedFirstRowHilbertDistance (R : ℚ≥0) :
    UniformlyDefinable.{u} (signedFirstRowHilbertDistancePredicate R) :=
  uniformlyDefinable_signedFirstRowInf _ (uniformlyDefinable_formula _)

theorem signedFirstRowHilbertDistancePredicate_decode (M : SecondBallModel.{u}) (R : ℚ≥0)
    (x : M.pre.Carrier R) :
    ((R : ℝ)+3) * (signedFirstRowHilbertDistancePredicate R M (fun _ => x) : ℝ) =
      signedFirstRowHilbertDistance M R x := by
  rw [signedFirstRowHilbertDistancePredicate, mul_coe_iInf _ (by positivity),
    signedFirstRowHilbertDistance]
  simp_rw [eval_hilbertRowBody, mul_div_cancel₀ _ (by positivity : (R : ℝ)+3 ≠ 0)]

private theorem left_le_common (R : ℚ≥0) : R ≤ R + 2 := le_add_of_nonneg_right (by positivity)
private theorem right_le_common (R : ℚ≥0) : (2 : ℚ≥0) ≤ R + 2 := by
  exact le_add_of_nonneg_left (zero_le R)

private def banachRowBody (R : ℚ≥0) : Formula language (rowContext R) :=
  .distance (inclusionTerm (left_le_common R) (.variable (.ofIndex 1)))
    (inclusionTerm (right_le_common R) (.variable (.ofIndex 0)))

/-- Banach distances are measured after the canonical inclusions into B_(R+2). -/
def signedFirstRowBanachDistance (M : SecondBallModel.{u}) (R : ℚ≥0) (x : M.pre.Carrier R) : ℝ :=
  ⨅ e : SignedFirstRow M,
    dist (includePoint M.pre (left_le_common R) x)
      (includePoint M.pre (right_le_common R) e.val.val)

/-- The Banach distance divided by the distance normalization of B_(R+2). -/
def signedFirstRowBanachDistancePredicate (R : ℚ≥0) : BanachPredicate.{u} (unaryContext R) :=
  fun M a => ⨅ e : SignedFirstRow M,
    (banachRowBody R).realize M.pre (secondCons M.pre e.val.val a)

theorem uniformlyDefinable_signedFirstRowBanachDistance (R : ℚ≥0) :
    UniformlyDefinable.{u} (signedFirstRowBanachDistancePredicate R) :=
  uniformlyDefinable_signedFirstRowInf _ (uniformlyDefinable_formula _)

private theorem eval_banachRowBody (M : SecondBallModel.{u}) (R : ℚ≥0)
    (x : M.pre.Carrier R) (e : M.pre.Carrier (2 : ℚ≥0)) :
    ((banachRowBody R).realize M.pre (secondCons M.pre e (fun _ => x)) : ℝ) =
      dist (includePoint M.pre (left_le_common R) x)
        (includePoint M.pre (right_le_common R) e) / boundary (R+2) := by
  change (normalizedDistance M.pre (R+2) (includePoint M.pre (left_le_common R) x)
    (includePoint M.pre (right_le_common R) e) : ℝ) = _
  rw [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
  rfl

theorem signedFirstRowBanachDistancePredicate_decode (M : SecondBallModel.{u}) (R : ℚ≥0)
    (x : M.pre.Carrier R) :
    (boundary (R+2) : ℝ) * (signedFirstRowBanachDistancePredicate R M (fun _ => x) : ℝ) =
      signedFirstRowBanachDistance M R x := by
  rw [signedFirstRowBanachDistancePredicate, mul_coe_iInf _ (boundary_pos _),
    signedFirstRowBanachDistance]
  simp_rw [eval_banachRowBody, mul_div_cancel₀ _ (boundary_pos _).ne']

/-- The actual subset of the second ball, including both signs. -/
def signedFirstRowSet (M : SecondBallModel.{u}) : Set (M.pre.Carrier (2 : ℚ≥0)) :=
  Set.range (fun e : SignedFirstRow M => e.val.val)

private theorem predicate_continuous {k : ℕ} {Γ : Context language k}
    {P : BanachPredicate.{u} Γ} (hP : UniformlyDefinable.{u} P) (M : SecondBallModel.{u}) :
    Continuous (P M) := by
  apply (Metric.uniformContinuous_iff.mpr ?_).continuous
  intro ε hε
  obtain ⟨φ,hφ⟩ := hP (ε/3) (by positivity)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp (φ.realize_uniformContinuous M.pre)
    (ε/3) (by positivity)
  refine ⟨δ,hδ,fun a b hab => ?_⟩
  have ha : dist (P M a) (φ.realize M.pre a) < ε/3 := hφ M a
  have hb : dist (φ.realize M.pre b) (P M b) < ε/3 := dist_comm (P M b) _ ▸ hφ M b
  have hf := hmod hab
  linarith [dist_triangle (P M a) (φ.realize M.pre a) (P M b),
    dist_triangle (φ.realize M.pre a) (φ.realize M.pre b) (P M b)]

/-- Membership consists of the intrinsic edge equation and the first-row test. -/
theorem mem_signedFirstRowSet_iff (M : SecondBallModel.{u}) (x : M.pre.Carrier (2 : ℚ≥0)) :
    x ∈ signedFirstRowSet M ↔
      edgeValue M.pre x = 0 ∧
      signedFirstRowPredicate (.variable (.ofIndex 0) : BallTerm (unaryContext 2) 2)
        M (fun _ => x) = falseValue := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.val.property, (signedFirstRowPredicate_on_edge _ M _ e.val rfl).trans
      (if_pos e.property)⟩
  · rintro ⟨he,hr⟩
    let e : Edge M := ⟨x,he⟩
    refine ⟨⟨e, ?_⟩,rfl⟩
    by_contra hn
    let t : BallTerm (unaryContext 2) 2 := .variable (.ofIndex 0)
    have h := (signedFirstRowPredicate_on_edge t M (fun _ => x) e rfl).trans (if_neg hn)
    have hv := congrArg Subtype.val (h.symm.trans hr)
    norm_num [falseValue,trueValue] at hv

theorem isClosed_signedFirstRowSet (M : SecondBallModel.{u}) :
    IsClosed (signedFirstRowSet M) := by
  have hχ : Continuous (fun x : M.pre.Carrier (2 : ℚ≥0) =>
      signedFirstRowPredicate (.variable (.ofIndex 0) : BallTerm (unaryContext 2) 2)
        M (fun _ => x)) :=
    (predicate_continuous (signedFirstRowPredicate_definable _) M).comp
      (continuous_pi fun _ => continuous_id)
  have he : Continuous (edgeValue M.pre) := by
    have h : Continuous (fun x : M.pre.Carrier (2 : ℚ≥0) =>
        (edgeFormula.realize M.pre (fun _ => x) : ℝ)) :=
      continuous_subtype_val.comp ((edgeFormula.realize_uniformContinuous M.pre).continuous.comp
        (continuous_pi fun _ => continuous_id))
    convert h.mul_const (3 : ℝ) using 1
    funext x
    rw [eval_edgeFormula M.pre M.modelsY, div_mul_cancel₀ _ (by norm_num)]
  rw [show signedFirstRowSet M = _ ∩ _ from Set.ext (mem_signedFirstRowSet_iff M)]
  exact (isClosed_eq he continuous_const).inter (isClosed_eq hχ continuous_const)

private theorem infDist_range {ι X : Type*} [PseudoMetricSpace X] (x : X) (f : ι → X) :
    Metric.infDist x (Set.range f) = ⨅ i, dist x (f i) := by
  rw [Metric.infDist_eq_iInf]
  change sInf (Set.range (fun y : Set.range f => dist x y)) = sInf (Set.range (dist x ∘ f))
  congr 1
  ext r
  constructor
  · rintro ⟨⟨y,i, rfl⟩,rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨f i,⟨i, rfl⟩⟩,rfl⟩

/-- In an arbitrary model, the signed row has this distance in the common
Banach ball of the two arguments. -/
theorem signedFirstRowBanachDistance_infDist (M : SecondBallModel.{u}) (R : ℚ≥0)
    (x : M.pre.Carrier R) :
    signedFirstRowBanachDistance M R x =
      Metric.infDist (includePoint M.pre (left_le_common R) x)
        (includePoint M.pre (right_le_common R) '' signedFirstRowSet M) := by
  rw [signedFirstRowSet, ← Set.range_comp', infDist_range]
  rfl

/-- On the second ball the Hilbert infimum is the intrinsic metric infimum
even for the abstract many-sorted model. -/
theorem signedFirstRowHilbertDistance_infDist (M : SecondBallModel.{u}) (x : HilbertBall M.model) :
    signedFirstRowHilbertDistance M 2 x =
      @Metric.infDist (HilbertBall M.model) (hilbertBallMetric M.model M.modelsY).toPseudoMetricSpace
        x (signedFirstRowSet M) := by
  letI : MetricSpace (HilbertBall M.model) := hilbertBallMetric M.model M.modelsY
  change _ = Metric.infDist x (Set.range (fun e : SignedFirstRow M => e.val.val))
  rw [infDist_range]
  rfl

open SignedQuotient in
/-- In the concrete space the set contains exactly the two signs of each
pair in the first row. Lean uses zero-based indices. -/
theorem mem_concrete_signedFirstRowSet_iff
    (x : RationalNormBall NormFormula.HalfGraph.Y 2) :
    x ∈ signedFirstRowSet concreteModel ↔
      ∃ p : CellGraph.Cell ℕ, p.row = 0 ∧ (x.val = pairVector p ∨ x.val = -pairVector p) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (concrete_signedFirstRow_iff e.val).mp e.property
  · rintro ⟨p,hp,hx⟩
    let y : SignedVector := ⟨x.val,p,hx⟩
    let e := signedEquiv.symm y
    refine ⟨⟨e,(concrete_signedFirstRow_iff e).mpr ⟨p,hp,hx⟩⟩, ?_⟩
    apply Subtype.ext
    rfl

section BanachCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (hE : Theory.Models theoryY (banachModel E))

/-- The same signed first row viewed as a subset of the entire Banach carrier. -/
def signedFirstRowInBanach : Set E :=
  Set.range (fun e : SignedFirstRow (SecondBallModel.ofBanach E hE) => e.val.val.val)

/-- The same signed first row in the recovered Hilbert metric. -/
def signedFirstRowInHilbert : Set (HilbertCarrier E hE) :=
  Set.range (fun e : SignedFirstRow (SecondBallModel.ofBanach E hE) => ⟨e.val.val.val⟩)

omit [CompleteSpace E] in
theorem firstRowHilbertPairDist_ofBanach (R : ℚ≥0)
    (x : RationalNormBall E R) (e : RationalNormBall E 2) :
    firstRowHilbertPairDist (banachModel E) R x e =
      dist (⟨x.val⟩ : HilbertCarrier E hE) ⟨e.val⟩ := by
  rw [dist_eq_norm, firstRowHilbertPairDist, hilbertDifferenceValue, minusSquareFormula,
    eval_applyUnary]
  let z : RationalNormBall E (R+2) :=
    (minusTerm R 2).realize (banachModel E) (Fin.cons x (fun _ => e))
  change hilbertNormValue (banachModel E) (R+2) z = recover .hilbert (x.val - e.val)
  rw [sub_eq_add_neg]
  exact (recover_eq_ball .hilbert hE (by positivity) z).symm

/-- The decoded Hilbert predicate is the distance to the actual row in the
recovered Hilbert carrier. -/
theorem signedFirstRowHilbertDistance_ofBanach (R : ℚ≥0) (x : RationalNormBall E R) :
    signedFirstRowHilbertDistance (SecondBallModel.ofBanach E hE) R x =
      Metric.infDist (⟨x.val⟩ : HilbertCarrier E hE) (signedFirstRowInHilbert hE) := by
  rw [signedFirstRowInHilbert, infDist_range, signedFirstRowHilbertDistance]
  exact congrArg iInf (funext fun e => firstRowHilbertPairDist_ofBanach hE R x e.val.val)

/-- The decoded Banach predicate is the distance to the actual row in the
original Banach carrier. -/
theorem signedFirstRowBanachDistance_ofBanach (R : ℚ≥0) (x : RationalNormBall E R) :
    signedFirstRowBanachDistance (SecondBallModel.ofBanach E hE) R x =
      Metric.infDist x.val (signedFirstRowInBanach hE) := by
  rw [signedFirstRowInBanach, infDist_range, signedFirstRowBanachDistance]
  rfl

theorem isClosed_signedFirstRowInBanach : IsClosed (signedFirstRowInBanach hE) := by
  have hb : IsClosed {x : E | ‖x‖ ≤ (2 : ℝ)} := isClosed_le continuous_norm continuous_const
  convert hb.isClosedMap_subtype_val _ (isClosed_signedFirstRowSet (SecondBallModel.ofBanach E hE))
    using 1
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.val.val,⟨e, rfl⟩,rfl⟩
  · rintro ⟨_,⟨e, rfl⟩,rfl⟩
    exact ⟨e, rfl⟩

theorem isClosed_signedFirstRowInHilbert : IsClosed (signedFirstRowInHilbert hE) := by
  convert (isClosed_signedFirstRowInBanach hE).preimage
    (HilbertCarrier.continuousLinearEquiv (hE := hE)).continuous using 1
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, rfl⟩
  · rintro ⟨e,he⟩
    refine ⟨e, ?_⟩
    change e.val.val.val = x.val at he
    cases x
    exact congrArg HilbertCarrier.mk he

theorem signedFirstRowBanachDistance_zero_iff (R : ℚ≥0) (x : RationalNormBall E R) :
    signedFirstRowBanachDistance (SecondBallModel.ofBanach E hE) R x = 0 ↔
      x.val ∈ signedFirstRowInBanach hE := by
  obtain ⟨e⟩ := signedFirstRowNonempty (SecondBallModel.ofBanach E hE)
  rw [signedFirstRowBanachDistance_ofBanach]
  exact ((isClosed_signedFirstRowInBanach hE).mem_iff_infDist_zero ⟨_,e, rfl⟩).symm

theorem signedFirstRowHilbertDistance_zero_iff (R : ℚ≥0) (x : RationalNormBall E R) :
    signedFirstRowHilbertDistance (SecondBallModel.ofBanach E hE) R x = 0 ↔
      (⟨x.val⟩ : HilbertCarrier E hE) ∈ signedFirstRowInHilbert hE := by
  obtain ⟨e⟩ := signedFirstRowNonempty (SecondBallModel.ofBanach E hE)
  rw [signedFirstRowHilbertDistance_ofBanach]
  exact ((isClosed_signedFirstRowInHilbert hE).mem_iff_infDist_zero ⟨_,e, rfl⟩).symm

end BanachCarrier

end
end YTheoryNIP.IntrinsicFormula
