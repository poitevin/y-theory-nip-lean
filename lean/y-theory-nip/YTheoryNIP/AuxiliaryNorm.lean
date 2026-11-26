import YTheoryNIP.AuxiliaryLanguage
import YTheoryNIP.BanachBallRadial

/-! The ordered-pair seminorm and the augmented norm in the auxiliary language. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula
open scoped NNReal RealInnerProductSpace Classical

noncomputable section

universe u

variable {I H : Type u} [Nonempty I] [LT I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def axesSum (A : Axes I H) (i j : I) : H := (A.E i).val + (A.F j).val

private def pairSeminorm (A : Axes I H) (ij : I × I) : Seminorm ℝ H :=
  if ij.1 < ij.2 then (normSeminorm ℝ ℝ).comp (innerSL ℝ (axesSum A ij.1 ij.2)).toLinearMap
  else 0

omit [Nonempty I] in
private theorem pairSeminorm_apply (A : Axes I H) (i j : I) (x : H) :
    pairSeminorm A (i,j) x =
      if i < j then |⟪x, axesSum A i j⟫| else 0 := by
  by_cases h : i < j
  · simp [pairSeminorm,h,Real.norm_eq_abs,real_inner_comm]
  · simp [pairSeminorm,h]

omit [Nonempty I] [LT I] [InnerProductSpace ℝ H] in
private theorem axesSum_norm (A : Axes I H) (i j : I) : ‖axesSum A i j‖ ≤ 2 :=
  (norm_add_le _ _).trans (by
    have he : ‖(A.E i).val‖ ≤ 1 := by exact_mod_cast (A.E i).property
    have hf : ‖(A.F j).val‖ ≤ 1 := by exact_mod_cast (A.F j).property
    linarith)

omit [Nonempty I] in
private theorem pairSeminorm_bound (A : Axes I H) (ij : I × I) (x : H) :
    pairSeminorm A ij x ≤ 2 * ‖x‖ := by
  rcases ij with ⟨i,j⟩
  rw [pairSeminorm_apply]
  split_ifs
  · exact (abs_real_inner_le_norm _ _).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (axesSum_norm A i j) (norm_nonneg x))
  · positivity

/-- The analytic ordered-pair seminorm on any standard presentation. -/
def q (A : Axes I H) : Seminorm ℝ H := ⨆ ij, pairSeminorm A ij

omit [Nonempty I] in
theorem q_apply (A : Axes I H) (x : H) :
    q A x = ⨆ i : I, ⨆ j : I, if i < j then |⟪x, axesSum A i j⟫| else 0 := by
  have hp : BddAbove (Set.range (pairSeminorm A)) := by
    refine ⟨(2 : ℝ≥0) • normSeminorm ℝ H, ?_⟩
    rintro _ ⟨ij,rfl⟩
    exact fun x => pairSeminorm_bound A ij x
  unfold q
  rw [Seminorm.iSup_apply hp, ciSup_prod (show BddAbove (Set.range
    (fun ij => pairSeminorm A ij x)) from ⟨2 * ‖x‖, by
      rintro _ ⟨ij,rfl⟩
      exact pairSeminorm_bound A ij x⟩)]
  simp only [pairSeminorm_apply]

theorem q_bound (A : Axes I H) (x : H) : q A x ≤ 2 * ‖x‖ := by
  rw [q_apply]
  apply ciSup_le
  intro i
  apply ciSup_le
  intro j
  rw [← pairSeminorm_apply]
  exact pairSeminorm_bound A (i,j) x

/-- The Banach space interpreted in a standard auxiliary presentation. -/
abbrev Interpreted (A : Axes I H) := AugmentedSpace (q A)

theorem augmented_upper (A : Axes I H) (x : H) :
    augmentedNorm (q A) x ≤ 3 * ‖x‖ := by
  apply (AugmentedSpace.upper (q A) (by norm_num : 0 ≤ (2 : ℝ)) (q_bound A) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.sqrt_le_iff.mpr
  norm_num

abbrev HContext {n : ℕ} (Γ : Fin n → ℚ≥0) : Context language n := fun i => some (Γ i)

abbrev HUnary (R : ℚ≥0) : Context language 1 := HContext (fun _ => R)

abbrev HTerm {n : ℕ} (Γ : Context language n) (R : ℚ≥0) := Term language Γ (some R)

def hnormAtom {n : ℕ} {Γ : Context language n} {R : ℚ≥0} (t : HTerm Γ R) :
    Formula language Γ :=
  .distance t (.func (.hilbert (.zero R)) fun i => i.elim0)

def hadd {n : ℕ} {Γ : Context language n} {R S : ℚ≥0}
    (x : HTerm Γ R) (y : HTerm Γ S) : HTerm Γ (R+S) :=
  .func (.hilbert (.add R S)) (Fin.cons x (Fin.cons y fun i => i.elim0))

def hneg {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (x : HTerm Γ R) : HTerm Γ R :=
  .func (.hilbert (.neg R)) fun _ => x

def hsub {n : ℕ} {Γ : Context language n} {R S : ℚ≥0}
    (x : HTerm Γ R) (y : HTerm Γ S) : HTerm Γ (R+S) := hadd x (hneg y)

theorem realize_hnormAtom {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (A : Axes I H) (t : HTerm Γ R) (a : (standard A).toPrestructure.Assignment Γ) :
    ((hnormAtom t).realize (standard A).toPrestructure a : ℝ) =
      ‖(t.realize (standard A).toPrestructure a : RationalNormBall H R).val‖ /
        IntrinsicFormula.boundary R := by
  rw [hnormAtom,Formula.realize.eq_def,normalizedDistance_coe,NNReal.coe_div,coe_nndist]
  change dist (_ : H) 0 / IntrinsicFormula.boundary R = _
  rw [dist_zero_right]

@[simp] theorem realize_hadd_val {n : ℕ} {Γ : Context language n} {R S : ℚ≥0}
    (A : Axes I H) (x : HTerm Γ R) (y : HTerm Γ S)
    (a : (standard A).toPrestructure.Assignment Γ) :
    (hadd x y |>.realize (standard A).toPrestructure a : RationalNormBall H (R+S)).val =
      (x.realize (standard A).toPrestructure a : RationalNormBall H R).val +
      (y.realize (standard A).toPrestructure a : RationalNormBall H S).val := rfl

@[simp] theorem realize_hneg_val {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (A : Axes I H) (x : HTerm Γ R) (a : (standard A).toPrestructure.Assignment Γ) :
    (hneg x |>.realize (standard A).toPrestructure a : RationalNormBall H R).val =
      -(x.realize (standard A).toPrestructure a : RationalNormBall H R).val := rfl

private def pairContext (R : ℚ≥0) : Context language 3 :=
  Context.cons none (Context.cons none (HUnary R))

def qScale (R : ℚ≥0) : ℝ := 2 * ((R : ℝ)+1)

theorem qScale_pos (R : ℚ≥0) : 0 < qScale R := by unfold qScale; positivity

private def pairGate (R : ℚ≥0) : Connective 3 :=
  Connective.ofContinuous
    (fun v => IntrinsicFormula.encode ((v 0 : ℝ) *
      |(IntrinsicFormula.boundary (R+2) * (v 1 : ℝ))^2 -
        (IntrinsicFormula.boundary (R+2) * (v 2 : ℝ))^2| / (4 * qScale R)))
    (by apply IntrinsicFormula.continuous_encode.comp; fun_prop)

private theorem pairGate_eval (R : ℚ≥0) (v : Fin 3 → TruthValue) :
    (pairGate R v : ℝ) = (IntrinsicFormula.encode ((v 0 : ℝ) *
      |(IntrinsicFormula.boundary (R+2) * (v 1 : ℝ))^2 -
        (IntrinsicFormula.boundary (R+2) * (v 2 : ℝ))^2| / (4 * qScale R)) : ℝ) := rfl

private def pairFormula (R : ℚ≥0) : Formula language (pairContext R) :=
  let i : Term language (pairContext R) none := .variable (.ofIndex 1)
  let j : Term language (pairContext R) none := .variable (.ofIndex 0)
  let x : HTerm (pairContext R) R := .variable (.ofIndex 2)
  let a := hadd (.func .row (fun _ => i)) (.func .col (fun _ => j))
  .connective (pairGate R) ![.predicate .lt (fun k => Fin.cases i (fun _ => j) k),
    hnormAtom (hadd x a), hnormAtom (hsub x a)]

/-- A formula for the normalized ordered-pair seminorm, using two index
quantifiers and Hilbert polarization. -/
def qFormula (R : ℚ≥0) : Formula language (HUnary R) :=
  .iSup none (.iSup none (pairFormula R))

set_option maxHeartbeats 1200000 in
private theorem pair_formula_eval (A : Axes I H) (R : ℚ≥0) (x : RationalNormBall H R)
    (i j : I) :
    ((pairFormula R).realize (standard A).toPrestructure
      (Fin.cons j (Fin.cons i (fun _ => x))) : ℝ) =
      (if i < j then |⟪x.val, axesSum A i j⟫| else 0) / qScale R := by
  rw [pairFormula,Formula.realize.eq_def]
  change (pairGate R _ : ℝ) = _
  rw [pairGate_eval]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    realize_hnormAtom,hsub,realize_hadd_val,realize_hneg_val]
  have hb : IntrinsicFormula.boundary (R+2) ≠ 0 := by
    unfold IntrinsicFormula.boundary
    exact_mod_cast (rationalBallMetricBound_pos (R+2)).ne'
  have hR : 0 ≤ (R : ℝ) := by positivity
  have hm : |⟪x.val, axesSum A i j⟫| ≤ qScale R :=
    (abs_real_inner_le_norm _ _).trans (by
      unfold qScale
      nlinarith [mul_le_mul x.property (axesSum_norm A i j) (norm_nonneg _)
        (show 0 ≤ (R : ℝ) by positivity)])
  have hlt : (Formula.predicate Predicate.lt
      (fun k : Fin 2 => Fin.cases (.variable (.ofIndex 1)) (fun _ => .variable (.ofIndex 0)) k) :
        Formula language (pairContext R)).realize (standard A).toPrestructure
          (Fin.cons j (Fin.cons i (fun _ => x))) = (if i < j then falseValue else trueValue) := by
    rw [Formula.realize.eq_def]
    change (standard A).predicateInterpretation Predicate.lt _ = _
    rw [standard_lt]
    rfl
  rw [hlt]
  simp only [show (1 : ℚ≥0) + 1 = 2 by norm_num]
  change (IntrinsicFormula.encode
    (((if i < j then falseValue else trueValue : TruthValue) : ℝ) *
      |(IntrinsicFormula.boundary (R+2) *
        (‖x.val + axesSum A i j‖ / IntrinsicFormula.boundary (R+2)))^2 -
       (IntrinsicFormula.boundary (R+2) *
        (‖x.val + -(axesSum A i j)‖ / IntrinsicFormula.boundary (R+2)))^2| / (4*qScale R)) : ℝ) = _
  simp only [mul_div_cancel₀ _ hb, ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real]
  rw [show (‖x.val‖^2 + 2 * ⟪x.val,axesSum A i j⟫ + ‖axesSum A i j‖^2) -
      (‖x.val‖^2 - 2 * ⟪x.val,axesSum A i j⟫ + ‖axesSum A i j‖^2) =
        4 * ⟪x.val,axesSum A i j⟫ by ring]
  by_cases hij : i < j
  · rw [if_pos hij,if_pos hij,falseValue_coe,one_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
    change min 1 (max 0 (|⟪x.val,axesSum A i j⟫| / qScale R)) = _
    rw [max_eq_right (div_nonneg (abs_nonneg _) (qScale_pos R).le),
      min_eq_right ((div_le_one₀ (qScale_pos R)).mpr hm)]
  · simp [hij,IntrinsicFormula.encode]

private theorem ciSup_div_pos {J : Type*} [Nonempty J] (f : J → ℝ)
    (hf : BddAbove (Set.range f)) {c : ℝ} (hc : 0 < c) :
    (⨆ j, f j / c) = (⨆ j, f j) / c := by
  have hdiv : BddAbove (Set.range fun j => f j / c) := by
    obtain ⟨b,hb⟩ := hf
    exact ⟨b/c, Set.forall_mem_range.mpr fun j => div_le_div_of_nonneg_right
      (hb (Set.mem_range_self j)) hc.le⟩
  apply le_antisymm
  · exact ciSup_le fun j => div_le_div_of_nonneg_right (le_ciSup hf j) hc.le
  · apply (div_le_iff₀ hc).mpr
    exact ciSup_le fun j => (div_le_iff₀ hc).mp (le_ciSup hdiv j)

theorem qFormula_eval (A : Axes I H) (R : ℚ≥0) (x : RationalNormBall H R) :
    ((qFormula R).realize (standard A).toPrestructure (fun _ => x) : ℝ) =
      q A x.val / qScale R := by
  change ((⨆ i : I, ⨆ j : I, (pairFormula R).realize (standard A).toPrestructure
    (Fin.cons j (Fin.cons i (fun _ => x))) : TruthValue) : ℝ) = _
  simp_rw [Set.Icc.coe_iSup zero_le_one, pair_formula_eval]
  rw [q_apply]
  have hb (i : I) : BddAbove (Set.range fun j : I => if i < j then |⟪x.val, axesSum A i j⟫| else 0) := by
    refine ⟨2*‖x.val‖, Set.forall_mem_range.mpr fun j => ?_⟩
    rw [← pairSeminorm_apply]
    exact pairSeminorm_bound A (i,j) x.val
  simp_rw [ciSup_div_pos _ (hb _) (qScale_pos R)]
  apply ciSup_div_pos _ _ (qScale_pos R)
  exact ⟨2*‖x.val‖, Set.forall_mem_range.mpr fun i => ciSup_le fun j =>
    by
      rw [← pairSeminorm_apply]
      exact pairSeminorm_bound A (i,j) x.val⟩

def normScale (R : ℚ≥0) : ℝ := 3 * ((R : ℝ) + 1)

theorem normScale_pos (R : ℚ≥0) : 0 < normScale R := by unfold normScale; positivity

private def normGate (R : ℚ≥0) : Connective 2 :=
  Connective.ofContinuous
    (fun v => IntrinsicFormula.encode
      (Real.sqrt ((IntrinsicFormula.boundary R * (v 0 : ℝ))^2 + (qScale R * (v 1 : ℝ))^2) /
        normScale R))
    (by apply IntrinsicFormula.continuous_encode.comp; fun_prop)

/-- Formula for the augmented norm divided by its fixed sort scale. -/
def normFormula (R : ℚ≥0) : Formula language (HUnary R) :=
  .connective (normGate R) ![hnormAtom (.variable (.ofIndex 0)), qFormula R]

theorem normFormula_eval (A : Axes I H) (R : ℚ≥0) (x : RationalNormBall H R) :
    ((normFormula R).realize (standard A).toPrestructure (fun _ => x) : ℝ) =
      augmentedNorm (q A) x.val / normScale R := by
  rw [normFormula,Formula.realize.eq_def]
  change (IntrinsicFormula.encode
    (Real.sqrt ((IntrinsicFormula.boundary R * ((hnormAtom (.variable (.ofIndex 0)) :
        Formula language (HUnary R)).realize (standard A).toPrestructure (fun _ => x) : ℝ))^2 +
      (qScale R * ((qFormula R).realize (standard A).toPrestructure (fun _ => x) : ℝ))^2) /
      normScale R) : ℝ) = _
  have hb : IntrinsicFormula.boundary R ≠ 0 := by
    unfold IntrinsicFormula.boundary
    exact_mod_cast (rationalBallMetricBound_pos R).ne'
  rw [realize_hnormAtom, qFormula_eval, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ (qScale_pos R).ne']
  change min 1 (max 0 (augmentedNorm (q A) x.val / normScale R)) = _
  rw [max_eq_right (div_nonneg (augmentedNorm_nonneg _ _) (normScale_pos R).le),
    min_eq_right ((div_le_one₀ (normScale_pos R)).mpr ?_)]
  have hr : augmentedNorm (q A) x.val ≤ 3 * (R : ℝ) :=
    (augmented_upper A _).trans (mul_le_mul_of_nonneg_left x.property (by norm_num))
  unfold normScale
  linarith

end
end YTheoryNIP.AuxiliaryLanguage
