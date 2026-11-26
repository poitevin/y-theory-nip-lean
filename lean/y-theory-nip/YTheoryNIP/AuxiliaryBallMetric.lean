import YTheoryNIP.AuxiliaryAbstractBalls
import ContinuousLogic.UniversalTheory

/-! The intrinsic augmented metric on the interpreted ball in an abstract
auxiliary model. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples NormFormula
open scoped NNReal

noncomputable section

/-- Transfer a continuous inequality between finitely many formula values
from the concrete auxiliary structure. -/
theorem transfer_formula_le {n k : ℕ} {Γ : Context language n}
    (M : Prestructure language) (hM : Theory.Models theory M)
    (f : Fin k → Formula language Γ) (g : (Fin k → TruthValue) → ℝ)
    (hg : Continuous g)
    (h : ∀ a, g (fun i => (f i).realize concrete.toPrestructure a) ≤ 0)
    (a : M.Assignment Γ) :
    g (fun i => (f i).realize M a) ≤ 0 := by
  let ψ : Formula language Γ :=
    .connective (Connective.ofContinuous (IntrinsicFormula.encode ∘ g)
      (IntrinsicFormula.continuous_encode.comp hg)) f
  have hs : (ψ.iSupAll Γ).sentenceValue concrete.toPrestructure = trueValue :=
    (ψ.iSupAll_sentenceValue_eq_trueValue_iff Γ concrete.toPrestructure).mpr fun a =>
      (IntrinsicFormula.encode_eq_trueValue_iff _).mpr (h a)
  have ht : (ψ.iSupAll Γ).sentenceValue M = trueValue :=
    ((Theory.elementarilyEquivalent_of_models_completeTheory _ _ hM) _).symm.trans hs
  exact (IntrinsicFormula.encode_eq_trueValue_iff _).mp
    ((ψ.iSupAll_sentenceValue_eq_trueValue_iff Γ M).mp ht a)

/-- Normalized value of the augmented norm applied to the difference of
two Hilbert terms in the same sort. -/
def differenceFormula {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (x y : HTerm Γ R) : Formula language Γ :=
  liftUnary (normFormula (R+R)) (hsub x y)

private abbrev pairContext (R : ℚ≥0) : Context language 2 :=
  HContext (fun _ : Fin 2 => R)

def augmentedDistFormula (R : ℚ≥0) : Formula language (pairContext R) :=
  differenceFormula (.variable (.ofIndex 0)) (.variable (.ofIndex 1))

/-- Augmented distance between two arbitrary points of the Hilbert sort.
On its interpreted subball this is the Banach metric. -/
def augmentedDist (M : Prestructure language) (R : ℚ≥0)
    (x y : M.Carrier (some R)) : ℝ :=
  normScale (R+R) * ((augmentedDistFormula R).realize M ![x,y] : ℝ)

theorem augmentedDist_nonneg (M : Prestructure language) (R : ℚ≥0)
    (x y : M.Carrier (some R)) : 0 ≤ augmentedDist M R x y :=
  mul_nonneg (normScale_pos _).le ((augmentedDistFormula R).realize M ![x,y]).property.1

theorem eval_differenceFormula {n : ℕ} {Γ : Context language n} {R : ℚ≥0}
    (M : Prestructure language) (x y : HTerm Γ R) (a : M.Assignment Γ) :
    normScale (R+R) * ((differenceFormula x y).realize M a : ℝ) =
      augmentedDist M R (x.realize M a) (y.realize M a) := by
  unfold augmentedDist augmentedDistFormula differenceFormula
  rw [realize_liftUnary,realize_liftUnary]
  apply congrArg (fun z : M.Carrier (some (R+R)) =>
    normScale (R+R) * ((normFormula (R+R)).realize M (fun _ => z) : ℝ))
  unfold hsub hadd
  rw [Term.realize,Term.realize]
  apply congrArg (M.functionInterpretation (.hilbert (.add R R)))
  funext i
  fin_cases i <;> rfl

theorem augmentedDist_concrete (R : ℚ≥0)
    (x y : RationalNormBall HalfGraph.HilbertSpace R) :
    augmentedDist concrete.toPrestructure R x y = HalfGraph.yNorm (x.val-y.val) := by
  rw [augmentedDist,augmentedDistFormula,differenceFormula,realize_liftUnary,normFormula_eval,
    mul_div_cancel₀ _ (normScale_pos _).ne']
  simp only [hsub,realize_hadd_val,realize_hneg_val,← sub_eq_add_neg]
  exact congrArg (fun p => augmentedNorm p (x.val-y.val)) q_concrete

private theorem augmentedDist_tri (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) (x y z : M.Carrier (some R)) :
    augmentedDist M R x z ≤ augmentedDist M R x y + augmentedDist M R y z := by
  let Γ : Context language 3 := HContext (fun _ : Fin 3 => R)
  let x' : HTerm Γ R := .variable (.ofIndex 0)
  let y' : HTerm Γ R := .variable (.ofIndex 1)
  let z' : HTerm Γ R := .variable (.ofIndex 2)
  let f : Fin 3 → Formula language Γ :=
    ![differenceFormula x' z',differenceFormula x' y',differenceFormula y' z']
  let g (v : Fin 3 → TruthValue) := normScale (R+R) * (v 0 : ℝ) -
    (normScale (R+R) * (v 1 : ℝ) + normScale (R+R) * (v 2 : ℝ))
  have hg : Continuous g := by unfold g; fun_prop
  have h := transfer_formula_le M hM f g hg (fun a => by
    change normScale (R+R) * ((differenceFormula x' z').realize concrete.toPrestructure a : ℝ) -
      (normScale (R+R) * ((differenceFormula x' y').realize concrete.toPrestructure a : ℝ) +
        normScale (R+R) * ((differenceFormula y' z').realize concrete.toPrestructure a : ℝ)) ≤ 0
    simp only [eval_differenceFormula,augmentedDist_concrete]
    let u := (a 0 : RationalNormBall HalfGraph.HilbertSpace R).val
    let v := (a 1 : RationalNormBall HalfGraph.HilbertSpace R).val
    let w := (a 2 : RationalNormBall HalfGraph.HilbertSpace R).val
    change HalfGraph.yNorm (u-w) - (HalfGraph.yNorm (u-v) + HalfGraph.yNorm (v-w)) ≤ 0
    exact sub_nonpos.mpr (by
      rw [show u-w = (u-v)+(v-w) by abel]
      exact map_add_le_add HalfGraph.ySeminorm _ _)) ![x,y,z]
  change normScale (R+R) * ((differenceFormula x' z').realize M ![x,y,z] : ℝ) -
    (normScale (R+R) * ((differenceFormula x' y').realize M ![x,y,z] : ℝ) +
      normScale (R+R) * ((differenceFormula y' z').realize M ![x,y,z] : ℝ)) ≤ 0 at h
  simpa only [eval_differenceFormula,sub_nonpos] using h

private theorem augmentedDist_comm (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) (x y : M.Carrier (some R)) :
    augmentedDist M R x y = augmentedDist M R y x := by
  let x' : HTerm (pairContext R) R := .variable (.ofIndex 0)
  let y' : HTerm (pairContext R) R := .variable (.ofIndex 1)
  have h := transfer_formula_le M hM ![differenceFormula x' y',differenceFormula y' x']
    (fun v => |normScale (R+R) * (v 0 : ℝ) - normScale (R+R) * (v 1 : ℝ)|)
    (by fun_prop) (fun a => by
      change |normScale (R+R) * ((differenceFormula x' y').realize concrete.toPrestructure a : ℝ) -
        normScale (R+R) * ((differenceFormula y' x').realize concrete.toPrestructure a : ℝ)| ≤ 0
      simp only [eval_differenceFormula,augmentedDist_concrete]
      let u := (x'.realize concrete.toPrestructure a : RationalNormBall HalfGraph.HilbertSpace R).val
      let v := (y'.realize concrete.toPrestructure a : RationalNormBall HalfGraph.HilbertSpace R).val
      change |HalfGraph.ySeminorm (u-v) - HalfGraph.ySeminorm (v-u)| ≤ 0
      rw [← neg_sub u v,map_neg_eq_map,sub_self,abs_zero]) ![x,y]
  change |normScale (R+R) * ((differenceFormula x' y').realize M ![x,y] : ℝ) -
    normScale (R+R) * ((differenceFormula y' x').realize M ![x,y] : ℝ)| ≤ 0 at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [eval_differenceFormula] using h))

private theorem distAtom_eval (M : Prestructure language) (R : ℚ≥0)
    (x y : M.Carrier (some R)) :
    IntrinsicFormula.boundary R * (normalizedDistance M (some R) x y : ℝ) = dist x y := by
  rw [normalizedDistance_coe,NNReal.coe_div,coe_nndist]
  exact mul_div_cancel₀ _ (IntrinsicFormula.boundary_pos R).ne'

private def comparisonFormulas (R : ℚ≥0) : Fin 2 → Formula language (pairContext R) :=
  let x : HTerm (pairContext R) R := .variable (.ofIndex 0)
  let y : HTerm (pairContext R) R := .variable (.ofIndex 1)
  ![.distance x y,differenceFormula x y]

private def comparisonExpr (R : ℚ≥0) (v : Fin 2 → TruthValue) : ℝ :=
  max (IntrinsicFormula.boundary R * (v 0 : ℝ) - normScale (R+R) * (v 1 : ℝ))
    (normScale (R+R) * (v 1 : ℝ) - Real.sqrt 3 * (IntrinsicFormula.boundary R * (v 0 : ℝ)))

private theorem comparison_eval (N : Prestructure language) (R : ℚ≥0)
    (a : N.Assignment (pairContext R)) :
    comparisonExpr R (fun i => (comparisonFormulas R i).realize N a) =
        max (dist (a 0) (a 1) - augmentedDist N R (a 0) (a 1))
          (augmentedDist N R (a 0) (a 1) - Real.sqrt 3 * dist (a 0) (a 1)) := by
    unfold comparisonExpr
    let x' : HTerm (pairContext R) R := .variable (.ofIndex 0)
    let y' : HTerm (pairContext R) R := .variable (.ofIndex 1)
    change max (IntrinsicFormula.boundary R * (normalizedDistance N (some R) (a 0) (a 1) : ℝ) -
      normScale (R+R) * ((differenceFormula x' y').realize N a : ℝ)) _ = _
    rw [distAtom_eval,eval_differenceFormula]
    change max _ (normScale (R+R) * ((differenceFormula x' y').realize N a : ℝ) -
      Real.sqrt 3 * (IntrinsicFormula.boundary R *
        (normalizedDistance N (some R) (a 0) (a 1) : ℝ))) = _
    rw [distAtom_eval,eval_differenceFormula]
    rfl

/-- The original Hilbert metric and the augmented metric induce the same
uniform structure. Both sharp norm comparisons transfer from the concrete
auxiliary model. -/
theorem augmentedDist_comparison (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) (x y : M.Carrier (some R)) :
    dist x y ≤ augmentedDist M R x y ∧
      augmentedDist M R x y ≤ Real.sqrt 3 * dist x y := by
  have h := transfer_formula_le M hM (comparisonFormulas R) (comparisonExpr R)
    (by unfold comparisonExpr; fun_prop) (fun a => by
    rw [comparison_eval,augmentedDist_concrete,max_le_iff]
    let u := (a 0 : RationalNormBall HalfGraph.HilbertSpace R).val
    let v := (a 1 : RationalNormBall HalfGraph.HilbertSpace R).val
    rw [show dist (a 0 : RationalNormBall HalfGraph.HilbertSpace R) (a 1) =
      ‖u-v‖ from (show dist u v = _ from dist_eq_norm _ _)]
    exact ⟨sub_nonpos.mpr (HalfGraph.norm_le_yNorm _),
      sub_nonpos.mpr (HalfGraph.yNorm_le_sqrtThree_mul_norm _)⟩) ![x,y]
  rw [comparison_eval M R (![x,y] : M.Assignment (pairContext R)),max_le_iff,sub_nonpos,sub_nonpos] at h
  exact h

/-- The augmented pseudometric on the genuine zero subball. Separation
follows from separation in the auxiliary structure. -/
@[implicit_reducible]
def modelBallMetric (M : Prestructure language) (hM : Theory.Models theory M)
    (R : ℚ≥0) : PseudoMetricSpace (ModelBall M R) where
  dist x y := augmentedDist M R x.val y.val
  dist_self x := le_antisymm (by simpa using (augmentedDist_comparison M hM R x.val x.val).2)
    (augmentedDist_nonneg M R _ _)
  dist_comm x y := augmentedDist_comm M hM R x.val y.val
  dist_triangle x y z := augmentedDist_tri M hM R x.val y.val z.val

end
end YTheoryNIP.AuxiliaryLanguage
