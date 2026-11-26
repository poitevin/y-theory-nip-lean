import YTheoryNIP.StepOneIndexUltrapower
import YTheoryNIP.IntrinsicGeometry
import NormFormula.Analytic.BanachUltrapower
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Coordinate vectors and the coordinate supremum in the analytic Hilbert ultrapower. -/

namespace YTheoryNIP.StepOne

open Filter NormFormula NormFormula.BanachUltrapower NormFormula.HalfGraph CellGraph
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {Ω : Type*} (U : Ultrafilter Ω)

theorem ofBounded_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x y : lp (fun _ : Ω => H) ∞) :
    ofBounded U (x - y) = ofBounded U x - ofBounded U y :=
  UniformSpace.Completion.coe_sub _ _

theorem ofBounded_eq_of_eventuallyEq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y : lp (fun _ : Ω => H) ∞} (h : ∀ᶠ w in U, x w = y w) :
    ofBounded U x = ofBounded U y := by
  have hn := norm_ofBounded_eq U (x - y) (C := 0) (h.mono fun w hw => by simp only [lp.coeFn_sub, Pi.sub_apply, hw, sub_self, norm_zero])
  rwa [ofBounded_sub, norm_eq_zero, sub_eq_zero] at hn

theorem tendsto_inner_ofBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : lp (fun _ : Ω => H) ∞) :
    Tendsto (fun w => ⟪x w, y w⟫) U (𝓝 ⟪ofBounded U x, ofBounded U y⟫) := by
  have hpolar (a b : H) : ⟪a, b⟫ = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have h := (((tendsto_norm_ofBounded U (x + y)).pow 2).sub
    ((tendsto_norm_ofBounded U (x - y)).pow 2)).div_const (4 : ℝ)
  rw [ofBounded_add, ofBounded_sub] at h
  have hlim : ⟪ofBounded U x, ofBounded U y⟫ =
      (‖ofBounded U x + ofBounded U y‖ ^ 2 - ‖ofBounded U x - ofBounded U y‖ ^ 2) / 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hlim]
  simpa only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, ← hpolar] using h

private theorem inner_basis_right (x : RealL2) (i : ℕ) :
    ⟪x, basisVector i⟫ = x i := by
  rw [show basisVector i = lp.single 2 i 1 from rfl, lp.inner_single_right]
  change 1 * x i = _
  simp

private theorem inner_xVector (x : HilbertSpace) (i : ℕ) :
    ⟪x, xVector i⟫ = x.fst i := by
  rw [WithLp.prod_inner_apply]
  simp [inner_basis_right]

private theorem inner_yVector (x : HilbertSpace) (i : ℕ) :
    ⟪x, yVector i⟫ = x.snd i := by
  rw [WithLp.prod_inner_apply]
  simp [inner_basis_right]

def coordinateVector (side : Bool) : ℕ → HilbertSpace :=
  if side then yVector else xVector

private theorem coordinateVector_inner (s t : Bool) (i j : ℕ) :
    ⟪coordinateVector s i, coordinateVector t j⟫ =
      if s = t ∧ i = j then 1 else 0 := by
  cases s <;> cases t <;> simp [coordinateVector, inner_basis_right, basisVector_apply]

private theorem coordinateVector_norm (s : Bool) (i : ℕ) : ‖coordinateVector s i‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, coordinateVector_inner]
  simp

def coordinateFamily (s : Bool) (i : Ω → ℕ) : lp (fun _ : Ω => HilbertSpace) ∞ :=
  boundedFamily (coordinateVector s ∘ i) 1 (fun w => (coordinateVector_norm s (i w)).le)

/-- One of the two coordinate vectors, formed using the same ultrafilter as the index order. -/
def ultraCoordinate (s : Bool) (a : Index U) : BanachUltrapower U HilbertSpace :=
  Quotient.liftOn a (fun i => ofBounded U (coordinateFamily s i))
    (fun i j h => ofBounded_eq_of_eventuallyEq U
      ((show ∀ᶠ w in U, i w = j w from h).mono fun _ hw =>
        congrArg (coordinateVector s) hw))

abbrev ultraRow (a : Index U) := ultraCoordinate U false a
abbrev ultraColumn (a : Index U) := ultraCoordinate U true a

theorem ultraCoordinate_rep (s : Bool) (i : Ω → ℕ) :
    ultraCoordinate U s (i : Index U) =
      ofBounded U (boundedFamily (coordinateVector s ∘ i) 1
        (fun w => (coordinateVector_norm s (i w)).le)) := rfl

theorem ultraCoordinates_orthonormal :
    Orthonormal ℝ (fun p : Bool × Index U => ultraCoordinate U p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, a⟩ ⟨t, b⟩
  induction a, b using Germ.inductionOn₂ with
  | _ i j =>
    have h := tendsto_inner_ofBounded U (coordinateFamily s i) (coordinateFamily t j)
    change Tendsto (fun w => ⟪coordinateVector s (i w), coordinateVector t (j w)⟫)
      U (𝓝 ⟪ultraCoordinate U s (i : Index U), ultraCoordinate U t (j : Index U)⟫) at h
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    by_cases hs : s = t
    · subst t
      by_cases he : (i : Index U) = (j : Index U)
      · filter_upwards [Germ.coe_eq.mp he] with w hw
        rw [coordinateVector_inner]
        simp [he, hw]
      · have hne : ∀ᶠ w in U, i w ≠ j w := U.eventually_not.mpr (he ∘ Germ.coe_eq.mpr)
        filter_upwards [hne] with w hw
        rw [coordinateVector_inner]
        simp [he, hw]
    · exact .of_forall fun w => by
        simp only [coordinateVector_inner, Prod.mk.injEq, hs, false_and, if_false]

/-- The ultralimit of the concrete half-graph seminorm on bounded representatives. -/
def qOnRepresentatives (x : lp (fun _ : Ω => HilbertSpace) ∞) : lp (fun _ : Ω => ℝ) ∞ :=
  boundedFamily (fun w => qSeminorm (x w)) (Real.sqrt 2 * ‖x‖) fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
    exact (qSeminorm_le_sqrtTwo_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) _ _) (Real.sqrt_nonneg _))

def ultraQRep (x : lp (fun _ : Ω => HilbertSpace) ∞) : ℝ :=
  ‖ofBounded U (qOnRepresentatives x)‖

theorem tendsto_ultraQRep (x : lp (fun _ : Ω => HilbertSpace) ∞) :
    Tendsto (fun w => qSeminorm (x w)) U (𝓝 (ultraQRep U x)) := by
  simpa only [qOnRepresentatives, boundedFamily_apply, Real.norm_eq_abs,
    abs_of_nonneg (apply_nonneg (qSeminorm) _)] using
      tendsto_norm_ofBounded U (qOnRepresentatives x)

def ultraCellCoordinate (x : BanachUltrapower U HilbertSpace) (e : Cell (Index U)) : ℝ :=
  ⟪x, ultraRow U e.row⟫ + ⟪x, ultraColumn U e.col⟫

theorem tendsto_ultraCellCoordinate (x : lp (fun _ : Ω => HilbertSpace) ∞)
    (i j : Ω → ℕ) (h : (i : Index U) < j) :
    Tendsto (fun w => |(x w).fst (i w) + (x w).snd (j w)|) U
      (𝓝 |ultraCellCoordinate U (ofBounded U x) ⟨i, j, h⟩|) := by
  have hr := tendsto_inner_ofBounded U x (coordinateFamily false i)
  have hc := tendsto_inner_ofBounded U x (coordinateFamily true j)
  simpa only [coordinateFamily, coordinateVector, Bool.false_eq_true, if_false, if_true,
    boundedFamily_apply, Function.comp_apply, inner_xVector, inner_yVector, ultraCellCoordinate]
    using (hr.add hc).abs

/-- The specialization of (qultradecomp) on a bounded representative family. -/
theorem ultraQRep_eq_coordinate_sup (x : lp (fun _ : Ω => HilbertSpace) ∞) :
    ultraQRep U x = ⨆ e : Cell (Index U), |ultraCellCoordinate U (ofBounded U x) e| := by
  classical
  letI : Nonempty (Cell (Index U)) := ⟨corner⟩
  have hle (e : Cell (Index U)) : |ultraCellCoordinate U (ofBounded U x) e| ≤ ultraQRep U x := by
    rcases e with ⟨a, b, hab⟩
    induction a, b using Germ.inductionOn₂ with
    | _ i j =>
      apply le_of_tendsto_of_tendsto (tendsto_ultraCellCoordinate U x i j hab) (tendsto_ultraQRep U x)
      filter_upwards [(index_lt_iff U i j).mp hab] with w hw
      exact pairSeminorm_le_qSeminorm ⟨(i w, j w), hw⟩ (x w)
  have hbounded : BddAbove (Set.range fun e : Cell (Index U) =>
      |ultraCellCoordinate U (ofBounded U x) e|) := ⟨_, Set.forall_mem_range.mpr hle⟩
  refine le_antisymm ?_ (ciSup_le hle)
  by_contra! h
  let r := ((⨆ e : Cell (Index U), |ultraCellCoordinate U (ofBounded U x) e|) + ultraQRep U x) / 2
  have hr : r < ultraQRep U x := by dsimp [r]; linarith
  have he : ∀ᶠ w in U, r < qSeminorm (x w) := (tendsto_ultraQRep U x).eventually_const_lt hr
  have hex (w : Ω) (hw : r < qSeminorm (x w)) :
      ∃ p : OrderedPair, r < |(x w).fst p.val.1 + (x w).snd p.val.2| := by
    rw [qSeminorm_apply] at hw
    exact exists_lt_of_lt_ciSup hw
  let p (w : Ω) : OrderedPair :=
    if hw : r < qSeminorm (x w) then Classical.choose (hex w hw) else ⟨(0, 1), by decide⟩
  let i (w : Ω) := (p w).val.1
  let j (w : Ω) := (p w).val.2
  have hij : (i : Index U) < j := (index_lt_iff U i j).mpr (.of_forall fun w => (p w).property)
  have hl : r ≤ |ultraCellCoordinate U (ofBounded U x) ⟨i, j, hij⟩| := by
    apply ge_of_tendsto (tendsto_ultraCellCoordinate U x i j hij)
    filter_upwards [he] with w hw
    have hw' := (Classical.choose_spec (hex w hw)).le
    simpa [i, j, p, dif_pos hw] using hw'
  have := hl.trans (le_ciSup hbounded (⟨i, j, hij⟩ : Cell (Index U)))
  dsimp [r] at this
  linarith

end
end YTheoryNIP.StepOne
