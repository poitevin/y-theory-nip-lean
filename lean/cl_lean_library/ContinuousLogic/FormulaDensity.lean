import ContinuousLogic.ConnectiveDensity
import ContinuousLogic.Syntax.Countable

/-!
# Uniform density of rational formulas

Every semantic formula is uniformly approximated by a formula whose constants
and connective nodes carry rational codes.  The approximation is simultaneous
over all prestructures of the signature and all assignments.  At connective
nodes, compact-cube uniform continuity propagates approximations of the
children; at quantified nodes, truth-value suprema and infima preserve a
uniform pointwise error.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x

namespace Formula

/-- Every semantic formula admits a uniformly close formula in the rational
fragment, simultaneously in every prestructure and under every assignment. -/
theorem exists_rationalFormula_uniformly_close
    {L : Signature.{u, v, w}} {arity : ℕ} {Γ : Context L arity}
    (formula : Formula L Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ rational : RationalFormula L Γ,
      ∀ (M : Prestructure.{u, v, w, x} L) (assignment : M.Assignment Γ),
        |(rational.toFormula.realize M assignment : ℝ) -
          (formula.realize M assignment : ℝ)| < ε := by
  induction formula generalizing ε with
  | distance left right =>
      refine ⟨.distance left right, ?_⟩
      intro M assignment
      simpa using hε
  | predicate symbol arguments =>
      refine ⟨.predicate symbol arguments, ?_⟩
      intro M assignment
      simpa using hε
  | constant value =>
      have hinterval : (value : ℝ) - ε < (value : ℝ) + ε := by
        linarith
      obtain ⟨rational, hlower, hupper⟩ := exists_rat_btwn hinterval
      refine ⟨.constant rational, ?_⟩
      intro M assignment
      have hvalue : clampTruthValue (value : ℝ) = value := by
        apply Subtype.ext
        simp [clampTruthValue, value.property.1, value.property.2]
      change |(clampTruthValue (rational : ℝ) : ℝ) - (value : ℝ)| < ε
      rw [← hvalue]
      exact (abs_clampTruthValue_sub_clampTruthValue_le
        (rational : ℝ) value).trans_lt (by
          rw [abs_lt]
          constructor <;> linarith)
  | connective connective children induction =>
      obtain ⟨δ, hδ, hmodulus⟩ :=
        connective.exists_coordinatewise_tolerance (half_pos hε)
      choose inputs hclose using fun coordinate => induction coordinate hδ
      obtain ⟨code, hcode⟩ :=
        connective.exists_rationalLatticeCode_uniformly_close (half_pos hε)
      refine ⟨.connective code inputs, ?_⟩
      intro M assignment
      simp only [RationalFormula.toFormula, Formula.realize,
        RationalLatticeCode.toConnective_apply]
      have hchildren :
          |(connective (fun coordinate =>
              (inputs coordinate).toFormula.realize M assignment) : ℝ) -
            (connective (fun coordinate =>
              (children coordinate).realize M assignment) : ℝ)| < ε / 2 :=
        hmodulus _ _ fun coordinate => hclose coordinate M assignment
      calc
        |(code.toConnective (fun coordinate =>
              (inputs coordinate).toFormula.realize M assignment) : ℝ) -
            (connective (fun coordinate =>
              (children coordinate).realize M assignment) : ℝ)| ≤
          |(code.toConnective (fun coordinate =>
                (inputs coordinate).toFormula.realize M assignment) : ℝ) -
              (connective (fun coordinate =>
                (inputs coordinate).toFormula.realize M assignment) : ℝ)| +
            |(connective (fun coordinate =>
                (inputs coordinate).toFormula.realize M assignment) : ℝ) -
              (connective (fun coordinate =>
                (children coordinate).realize M assignment) : ℝ)| :=
          abs_sub_le _ _ _
        _ < ε := by
          have hcode' := hcode (fun coordinate =>
            (inputs coordinate).toFormula.realize M assignment)
          linarith
  | iSup sort body induction =>
      obtain ⟨rational, hclose⟩ := induction (half_pos hε)
      refine ⟨.iSup sort rational, ?_⟩
      intro M assignment
      simp only [RationalFormula.toFormula, Formula.realize]
      have hbound := abs_coe_iSup_sub_coe_iSup_le
        (fun value : M.Carrier sort =>
          rational.toFormula.realize M (Fin.cons value assignment))
        (fun value : M.Carrier sort =>
          body.realize M (Fin.cons value assignment))
        (fun value => (hclose M (Fin.cons value assignment)).le)
      exact hbound.trans_lt (half_lt_self hε)
  | iInf sort body induction =>
      obtain ⟨rational, hclose⟩ := induction (half_pos hε)
      refine ⟨.iInf sort rational, ?_⟩
      intro M assignment
      simp only [RationalFormula.toFormula, Formula.realize]
      have hbound := abs_coe_iInf_sub_coe_iInf_le
        (fun value : M.Carrier sort =>
          rational.toFormula.realize M (Fin.cons value assignment))
        (fun value : M.Carrier sort =>
          body.realize M (Fin.cons value assignment))
        (fun value => (hclose M (Fin.cons value assignment)).le)
      exact hbound.trans_lt (half_lt_self hε)

end Formula

end

end ContinuousLogic
