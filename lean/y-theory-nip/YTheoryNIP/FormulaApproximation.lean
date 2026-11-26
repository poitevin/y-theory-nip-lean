import YTheoryNIP.ApproximationPower
import YTheoryNIP.ApproximationOrder
import YTheoryNIP.UltrapowerBlocks

/-! Uniform approximation of quantified formulas by finite coordinate data. -/

namespace YTheoryNIP.FormulaApproximation

open NormFormula.HalfGraph
open ApproximationOrder Filter OmittedColumnPower OrderPowerTypes FinitePowerCoordinates OrderPowerRelabel
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 600000

/-- The two families of indexed coefficients of the concrete vector. -/
def coordinate (column : Bool) (x : Y) (k : ℕ) : ℝ :=
  if column then x.toHilbert.snd k else x.toHilbert.fst k

/-- The four hypotheses of the approximation lemma, for the given paired
finite sets. The Gram matrix here is for the full Hilbert geometry. -/
structure Data {m : ℕ} {Γ : Context language m} (δ : ℝ) (L : ℕ)
    {S T : Finset ℕ} (f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ))
    (x y : concreteY.Assignment Γ) : Prop where
  outside_left : ∀ (i : Fin m) (column : Bool) (k : ℕ), k ∉ S → |coordinate column (x i).val k| < δ
  outside_right : ∀ (i : Fin m) (column : Bool) (k : ℕ), k ∉ T → |coordinate column (y i).val k| < δ
  gaps : TruncatedGaps.Match L f
  coefficients : ∀ (i : Fin m) (column : Bool) (k : ↥(↑S : Set ℕ)),
    |coordinate column (x i).val k.val - coordinate column (y i).val (f k).val| < δ
  gram : ∀ i j : Fin m,
    |⟪(x i).val.toHilbert,(x j).val.toHilbert⟫ - ⟪(y i).val.toHilbert,(y j).val.toHilbert⟫| < δ

variable (U : Ultrafilter ℕ)

local notation "G" => GermOf U ℕ

private def δseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem δseq_pos (n : ℕ) : 0 < δseq n := by unfold δseq; positivity

private theorem tendsto_δseq (hU : (U : Filter ℕ) ≤ atTop) :
    Tendsto δseq U (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU

private theorem eq_of_small {v w : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto v U (𝓝 a)) (hb : Tendsto w U (𝓝 b))
    (hU : (U : Filter ℕ) ≤ atTop) (h : ∀ᶠ n in U, |v n - w n| ≤ 2 * δseq n) : a = b := by
  have hh := le_of_tendsto_of_tendsto (ha.sub hb).abs
    ((tendsto_δseq U hU).const_mul 2) h
  simp only [mul_zero, abs_nonpos_iff, sub_eq_zero] at hh
  exact hh

private theorem tendsto_zero_of_small {v : ℕ → ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (h : ∀ᶠ n in U, |v n| ≤ 2 * δseq n) :
    Tendsto (fun n => |v n|) U (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_δseq U hU).const_mul (2 : ℝ))
  · exact .of_forall fun _ => abs_nonneg _
  · exact h

private theorem mapped_col (p : ℕ → Equiv.Perm ℕ) (hp : ∀ n, p n 0 = 0)
    (v : ℕ → ApproximationPower.Col) :
    axesEquiv U (permPower U p) (permPower_bot U p hp) (.inr (v : GermOf U ApproximationPower.Col)) =
      .inr (((fun n => ⟨p n (v n).val,
        Nat.pos_of_ne_zero (fun h => (v n).property.ne' ((p n).injective (h.trans (hp n).symm)))⟩) :
        ℕ → ApproximationPower.Col) : GermOf U ApproximationPower.Col) := by
  have hc := label_axesEquiv U (permPower U p) (permPower_bot U p hp)
    (.inr (v : GermOf U ApproximationPower.Col))
  change Sum.inr _ = Sum.inr _
  congr 1
  apply colGerm_injective U
  exact hc

/-- Uniform approximation on fixed actual rational balls, including arbitrary
nested quantifiers. The cutoff and tolerance are independent of both finite sets. -/
theorem uniform_formula_approximation {m : ℕ} {Γ : Context language m}
    (φ : Formula language Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (L : ℕ), 0 < δ ∧ 0 < L ∧
      ∀ {S T : Finset ℕ} (f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ))
        (x y : concreteY.Assignment Γ), Data δ L f x y →
        |(φ.realize concreteY x : ℝ) - (φ.realize concreteY y : ℝ)| < ε := by
  classical
  by_contra! hn
  have bad (n : ℕ) := hn (δseq n) (n+1) (δseq_pos n) (by omega)
  choose S T f x y hdata hbad using bad
  choose p hp0 hp using fun n => (hdata n).gaps.exists_perm (by omega)
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  let e := permPower U p
  let he := permPower_bot U p hp0
  let X (i : Fin m) := ApproximationPower.point U (Γ i) (fun n => x n i)
  let Y' (i : Fin m) := ApproximationPower.point U (Γ i) (fun n => y n i)
  have hclose (i : Fin m) (side : Bool) (v : ℕ → ℕ) (n : ℕ) :
      |coordinate side (x n i).val (v n) -
        coordinate side (y n i).val (p n (v n))| ≤ 2 * δseq n := by
    by_cases hv : v n ∈ S n
    · rw [hp n ⟨v n,hv⟩]
      exact ((hdata n).coefficients i side ⟨v n,hv⟩).le.trans (by linarith [δseq_pos n])
    · have hym : p n (v n) ∉ T n := by
        intro hh
        obtain ⟨u,hu⟩ := (f n).surjective ⟨p n (v n),hh⟩
        have heq : p n u.val = p n (v n) := (hp n u).trans (congrArg Subtype.val hu)
        exact hv ((p n).injective heq ▸ u.property)
      let a := coordinate side (x n i).val (v n)
      let b := coordinate side (y n i).val (p n (v n))
      have htriangle : |a - b| ≤ |a| + |b| := by
        simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le a 0 b)
      exact htriangle.trans (by
        linarith [(hdata n).outside_left i side _ hv,(hdata n).outside_right i side _ hym])
  have hout (i : Fin m) (v : AxisIndex U ℕ) (hv : label U v ∉ internalLabels U S) :
      PowerTupleType.coeff U (X i).val v = 0 := by
    rcases v with v | v
    · induction v using Germ.inductionOn with
      | _ v =>
        apply eq_of_small U (ApproximationPower.tendsto_row U (Γ i) (fun n => x n i) v)
          tendsto_const_nhds hU
        have hh : ∀ᶠ n in U, v n ∉ S n := U.eventually_not.mpr (fun hh => hv ((internalLabels_mem U).mpr hh))
        filter_upwards [hh] with n hn
        simp only [sub_zero]
        exact ((hdata n).outside_left i false _ hn).le.trans (by linarith [δseq_pos n])
    · induction v using Germ.inductionOn with
      | _ v =>
        apply eq_of_small U (ApproximationPower.tendsto_col U (Γ i) (fun n => x n i) v)
          tendsto_const_nhds hU
        have hh : ∀ᶠ n in U, (v n).val ∉ S n := U.eventually_not.mpr
          (fun hh => hv ((internalLabels_mem U (f := fun n => (v n).val)).mpr hh))
        filter_upwards [hh] with n hn
        simp only [sub_zero]
        exact ((hdata n).outside_left i true _ hn).le.trans (by linarith [δseq_pos n])
  have hcoeff (i : Fin m) (v : AxisIndex U ℕ) :
      PowerTupleType.coeff U (X i).val v =
        PowerTupleType.coeff U (Y' i).val (axesEquiv U e he v) := by
    rcases v with v | v
    · induction v using Germ.inductionOn with
      | _ v =>
        change _ = PowerTupleType.coeff U (Y' i).val (.inl (((fun n => p n (v n)) : ℕ → ℕ) : GermOf U ℕ))
        exact eq_of_small U
          (ApproximationPower.tendsto_row U (Γ i) (fun n => x n i) v)
          (ApproximationPower.tendsto_row U (Γ i) (fun n => y n i) (fun n => p n (v n)))
          hU (.of_forall (hclose i false v))
    · induction v using Germ.inductionOn with
      | _ v =>
        change _ = PowerTupleType.coeff U (Y' i).val (axesEquiv U (permPower U p) (permPower_bot U p hp0)
          (.inr (v : GermOf U ApproximationPower.Col)))
        rw [mapped_col U p hp0 v]
        apply eq_of_small U
          (ApproximationPower.tendsto_col U (Γ i) (fun n => x n i) v)
          (ApproximationPower.tendsto_col U (Γ i) (fun n => y n i) _) hU
        exact .of_forall (hclose i true (fun n => (v n).val))
  have hzero (i : Fin m) :
      (PowerTupleType.picture U (X i).val).snd = (PowerTupleType.picture U (Y' i).val).snd := by
    apply ApproximationPower.picture_snd_eq_of_tendsto U
    apply tendsto_zero_of_small U hU
    apply Filter.Eventually.of_forall
    intro n
    have h := hclose i true (fun _ => 0) n
    rw [hp0 n] at h
    exact h
  have hg (i j : Fin m) := eq_of_small U
    (ApproximationPower.tendsto_gram U (Γ i) (Γ j) (fun n => x n i) (fun n => x n j))
    (ApproximationPower.tendsto_gram U (Γ i) (Γ j) (fun n => y n i) (fun n => y n j))
    hU (.of_forall fun n => ((hdata n).gram i j).le.trans (by linarith [δseq_pos n]))
  have hformula := PowerTupleType.formula_eq_of_coeff_gram U hU (internalLabels U S) e he
    (matches_internal U hU S T f (fun n => (hdata n).gaps) p hp) φ X Y' hout hcoeff hzero hg
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((ApproximationPower.tendsto_formula U φ (fun i n => x n i)).sub
      (ApproximationPower.tendsto_formula U φ (fun i n => y n i))).abs (.of_forall hbad)
  let M := BanachBallPower.analyticPowerPre U ApproximationPower.Space
  change ε ≤ |(φ.realize M X : ℝ) - (φ.realize M Y' : ℝ)| at hlim
  rw [hformula, sub_self, abs_zero] at hlim
  exact hε.not_ge hlim

end
end YTheoryNIP.FormulaApproximation
