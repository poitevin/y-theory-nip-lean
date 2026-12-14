import ContinuousLogic.Syntax.Formula
import Mathlib.Tactic.FinCases

/-!
# Structure-independent formula continuity

Every formula receives a recursively computed direct distance control.  The
quantifier cases reuse the child control: extending two assignments by the
same bound value does not enlarge their sup distance, and truth-value suprema
and infima are nonexpansive for uniform pointwise bounds.
-/

namespace ContinuousLogic

open scoped NNReal

universe u v w x

/-- A direct control for the normalized metric atom on a bounded sort. -/
noncomputable def normalizedDistanceModulus {L : Signature.{u, v, w}}
    (sort : L.SortType) : DistanceControl :=
  DistanceControl.lipschitz (2 / L.metricBound sort)

/-- The normalized metric, viewed as a function of two coordinates, satisfies
its canonical direct control. -/
theorem normalizedDistance_controls {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :
    (normalizedDistanceModulus sort).Controls
      (fun values : Fin 2 → M.Carrier sort ↦
        normalizedDistance M sort (values 0) (values 1)) := by
  apply DistanceControl.controls_of_lipschitzWith
  apply LipschitzWith.of_dist_le_mul
  intro first second
  let bound : ℝ := L.metricBound sort
  have bound_pos : 0 < bound := by
    exact_mod_cast L.metricBound_pos sort
  have coordinate_bound :
      dist (first 0) (second 0) + dist (first 1) (second 1) ≤
        2 * dist first second := by
    calc
      dist (first 0) (second 0) + dist (first 1) (second 1) ≤
          dist first second + dist first second := by
        gcongr <;> exact dist_le_pi_dist _ _ _
      _ = 2 * dist first second := by ring
  have metric_bound :
      dist (dist (first 0) (first 1)) (dist (second 0) (second 1)) ≤
        2 * dist first second :=
    (dist_dist_dist_le _ _ _ _).trans coordinate_bound
  change dist
      (dist (first 0) (first 1) / bound)
      (dist (second 0) (second 1) / bound) ≤
    ((2 / L.metricBound sort : ℝ≥0) : ℝ) * dist first second
  calc
    dist (dist (first 0) (first 1) / bound)
        (dist (second 0) (second 1) / bound) =
        dist (dist (first 0) (first 1))
          (dist (second 0) (second 1)) / bound := by
      simp only [Real.dist_eq, div_sub_div_same, abs_div,
        abs_of_pos bound_pos]
    _ ≤ (2 * dist first second) / bound := by
      exact div_le_div_of_nonneg_right metric_bound bound_pos.le
    _ = ((2 / L.metricBound sort : ℝ≥0) : ℝ) * dist first second := by
      simp only [NNReal.coe_div, NNReal.coe_ofNat]
      dsimp [bound]
      ring

/-- Adding the same leading value to two dependent assignments does not
enlarge their sup distance. -/
theorem nndist_cons_assignment_le {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {n : ℕ} {Γ : Context L n}
    (sort : L.SortType) (value : M.Carrier sort)
    (first second : M.Assignment Γ) :
    nndist (Fin.cons value first : M.Assignment (Context.cons sort Γ))
      (Fin.cons value second : M.Assignment (Context.cons sort Γ)) ≤
        nndist first second := by
  rw [nndist_pi_le_iff]
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change nndist value value ≤ nndist first second
    simpa only [nndist_self] using (zero_le (nndist first second))
  · exact nndist_le_pi_nndist first second j

namespace Formula

/-- The structure-independent direct distance control computed from a
formula. -/
noncomputable def modulus {L : Signature.{u, v, w}} :
    {n : ℕ} → {Γ : Context L n} → Formula L Γ → DistanceControl
  | _, _, .distance (sort := sort) left right =>
      (normalizedDistanceModulus sort).comp
        (DistanceControl.finSum ![left.modulus, right.modulus])
  | _, _, .predicate symbol arguments =>
      (L.predicateModulus symbol).comp
        (DistanceControl.finSum fun i ↦ (arguments i).modulus)
  | _, _, .constant _ => DistanceControl.zero
  | _, _, .connective gate children =>
      gate.modulus.comp
        (DistanceControl.finSum fun i ↦ (children i).modulus)
  | _, _, .iSup _ body => body.modulus
  | _, _, .iInf _ body => body.modulus

/-- The recursively computed modulus controls formula evaluation in every
prestructure. -/
theorem modulus_controls {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} (formula : Formula L Γ)
    (M : Prestructure.{u, v, w, x} L) :
    formula.modulus.Controls (formula.realize M) := by
  induction formula with
  | distance left right =>
      simpa [modulus, realize, Function.comp_def, Matrix.cons_val_zero,
        Matrix.cons_val_one] using
        (normalizedDistance_controls M _).comp
          (DistanceControl.finSum_controls
            ![left.modulus, right.modulus]
            ![left.realize M, right.realize M]
            (fun i ↦ by
              fin_cases i
              · simpa using left.modulus_controls M
              · simpa using right.modulus_controls M))
  | predicate symbol arguments =>
      simpa [modulus, realize, Function.comp_def] using
        (M.predicate_controls symbol).comp
          (DistanceControl.finSum_controls
            (fun i ↦ (arguments i).modulus)
            (fun i assignment ↦ (arguments i).realize M assignment)
            (fun i ↦ (arguments i).modulus_controls M))
  | constant value =>
      simpa [modulus, realize] using
        (DistanceControl.zero_controls_const (α := M.Assignment _) value)
  | connective gate children induction =>
      simpa [modulus, realize, Function.comp_def] using
        gate.control.comp
          (DistanceControl.finSum_controls
            (fun i ↦ (children i).modulus)
            (fun i assignment ↦ (children i).realize M assignment)
            induction)
  | iSup sort body induction =>
      intro first second
      apply nndist_iSup_le
      intro value
      exact (induction (Fin.cons value first) (Fin.cons value second)).trans
        (body.modulus.monotone
          (nndist_cons_assignment_le M sort value first second))
  | iInf sort body induction =>
      intro first second
      apply nndist_iInf_le
      intro value
      exact (induction (Fin.cons value first) (Fin.cons value second)).trans
        (body.modulus.monotone
          (nndist_cons_assignment_le M sort value first second))

/-- Formula evaluation is uniformly continuous in its finite assignment. -/
theorem realize_uniformContinuous {L : Signature.{u, v, w}} {n : ℕ}
    {Γ : Context L n} (formula : Formula L Γ)
    (M : Prestructure.{u, v, w, x} L) :
    UniformContinuous (formula.realize M) :=
  (formula.modulus_controls M).uniformContinuous

end Formula

end ContinuousLogic
