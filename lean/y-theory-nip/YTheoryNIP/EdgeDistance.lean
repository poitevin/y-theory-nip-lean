import ContinuousLogic.TruthValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The analytic distance and penalty arguments of Lemma 3.2. -/

namespace YTheoryNIP.EdgeDistance

open Filter Set ContinuousLogic

noncomputable section

section Distance

variable {A : Type*} [MetricSpace A] [CompleteSpace A]

/-- The metric on `A` is the Hilbert metric. The hypotheses are the witness
and Lipschitz identities used in the proof of Lemma 3.2. -/
theorem exists_near_zero (d : A → ℝ) (h₀ : ∀ x, 0 ≤ d x)
    (hL : ∀ x y, |d x - d y| ≤ dist x y)
    (hW : ∀ (x : A) (ε : ℝ), 0 < ε →
      ∃ y : A, d y < ε ∧ |dist x y - d x| < ε) (x : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : A, d y = 0 ∧ dist x y < d x + ε := by
  let c := ε / 8
  have hc : 0 < c := by dsimp [c]; positivity
  let err (n : ℕ) := c / 2 ^ n
  have hpos (n : ℕ) : 0 < err n := by dsimp [err]; positivity
  let next (n : ℕ) (y : A) := Classical.choose (hW y (err n) (hpos n))
  let seq (n : ℕ) : A := Nat.rec x next n
  have hstep (n : ℕ) :
      d (seq (n + 1)) < err n ∧ dist (seq n) (seq (n + 1)) < d (seq n) + err n := by
    have h := Classical.choose_spec (hW (seq n) (err n) (hpos n))
    exact ⟨h.1, by linarith [(abs_lt.mp h.2).2]⟩
  let tail (n : ℕ) := seq (n + 1)
  have htail (n : ℕ) : dist (tail n) (tail (n + 1)) ≤ (3 * c) / 2 / 2 ^ n := by
    apply le_of_lt
    calc
      dist (tail n) (tail (n + 1)) < d (seq (n + 1)) + err (n + 1) := (hstep (n + 1)).2
      _ < err n + err (n + 1) := add_lt_add_of_lt_of_le (hstep n).1 le_rfl
      _ = (3 * c) / 2 / 2 ^ n := by simp only [err, pow_succ]; ring
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two htail)
  have herr : Tendsto err atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [err, inv_pow, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hp
  have hdTail : Tendsto (d ∘ tail) atTop (nhds 0) :=
    squeeze_zero (fun n => h₀ (tail n)) (fun n => (hstep n).1.le) herr
  have hcont : Continuous d := by
    have hlip : LipschitzWith 1 d := LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Real.dist_eq] using hL a b
    exact hlip.continuous
  have hyZero : d y = 0 := tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hy) hdTail
  refine ⟨y, hyZero, ?_⟩
  have hfirst : dist x (tail 0) < d x + c := by
    simpa [seq, tail, err] using (hstep 0).2
  have hrest : dist (tail 0) y ≤ 3 * c := dist_le_of_le_geometric_two_of_tendsto₀ htail hy
  have htriangle := dist_triangle x (tail 0) y
  dsimp only [c] at hfirst hrest
  linarith

/-- Distance to the actual zero set, including its nonemptiness. -/
theorem infDist_zeroSet (d : A → ℝ) (h₀ : ∀ x, 0 ≤ d x)
    (hL : ∀ x y, |d x - d y| ≤ dist x y)
    (hW : ∀ (x : A) (ε : ℝ), 0 < ε →
      ∃ y : A, d y < ε ∧ |dist x y - d x| < ε) (x : A) :
    Metric.infDist x {y | d y = 0} = d x := by
  have hne : {y | d y = 0}.Nonempty := by
    obtain ⟨y, hy, _⟩ := exists_near_zero d h₀ hL hW x zero_lt_one
    exact ⟨y, hy⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨y, hy, hdist⟩ := exists_near_zero d h₀ hL hW x hε
    exact (Metric.infDist_le_dist_of_mem (x := x) (s := {z | d z = 0}) hy).trans hdist.le
  · rw [Metric.le_infDist hne]
    intro y hy
    have h := hL x y
    change d y = 0 at hy
    simpa [hy, abs_of_nonneg (h₀ x)] using h

end Distance

section Penalty

variable {A : Type*} [Nonempty A]

/-- Penalized infimum on the full ball. -/
def penalizedInf (d : A → ℝ) (ψ : A → TruthValue) (n : ℕ) : ℝ :=
  ⨅ z : A, min 1 ((ψ z : ℝ) + n * d z)

/-- The Banach distance `dB` controls the modulus of `ψ`, and `dH`
is the Hilbert distance used to find a nearby zero. -/
theorem penalizedInf_bounds (d : A → ℝ) (dH dB : A → A → ℝ)
    (ψ : A → TruthValue) (ω : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (hd : ∀ z, 0 ≤ d z) (hne : Nonempty {z // d z = 0})
    (hnear : ∀ z δ, d z < δ → ∃ e : A, d e = 0 ∧ dH z e < δ)
    (hcompare : ∀ z e, dB z e ≤ Real.sqrt 3 * dH z e)
    (hω₀ : 0 ≤ ω (Real.sqrt 3 / n))
    (hω : ∀ z e, dB z e ≤ Real.sqrt 3 / n →
      |(ψ z : ℝ) - (ψ e : ℝ)| ≤ ω (Real.sqrt 3 / n)) :
    let restricted := ⨅ e : {z // d z = 0}, (ψ e.val : ℝ)
    0 ≤ restricted - penalizedInf d ψ n ∧
      restricted - penalizedInf d ψ n ≤ ω (Real.sqrt 3 / n) := by
  letI := hne
  let r := ⨅ e : {z // d z = 0}, (ψ e.val : ℝ)
  have hb : BddBelow (range fun z : A => min 1 ((ψ z : ℝ) + n * d z)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact le_min zero_le_one (add_nonneg (ψ z).property.1
      (mul_nonneg (Nat.cast_nonneg _) (hd z)))⟩
  have hr : ∀ e : {z // d z = 0}, r ≤ ψ e.val := fun e =>
    ciInf_le (bddBelow_truthValueCoeRange (fun e : {z // d z = 0} => ψ e.val)) e
  have hr₁ : r ≤ 1 := by
    let e : {z // d z = 0} := Classical.choice hne
    exact (hr e).trans (ψ e.val).property.2
  constructor
  · apply sub_nonneg.mpr
    apply le_ciInf
    intro e
    have h := ciInf_le hb e.val
    simpa [penalizedInf, e.property, min_eq_right (ψ e.val).property.2] using h
  · change r - penalizedInf d ψ n ≤ _
    rw [sub_le_comm, penalizedInf]
    apply le_ciInf
    intro z
    apply le_min (by linarith)
    by_cases hz : d z < 1 / (n : ℝ)
    · obtain ⟨e, he, hze⟩ := hnear z _ hz
      have hB : dB z e ≤ Real.sqrt 3 / n := by
        calc
          dB z e ≤ Real.sqrt 3 * dH z e := hcompare z e
          _ ≤ Real.sqrt 3 * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hze.le (Real.sqrt_nonneg _)
          _ = _ := by ring
      linarith [hr ⟨e, he⟩, (abs_le.mp (hω z e hB)).1,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hd z)]
    · have hnd : 1 ≤ (n : ℝ) * d z := by
        have h := (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp (le_of_not_gt hz)
        simpa only [mul_comm] using h
      linarith [(ψ z).property.1]

end Penalty

end
end YTheoryNIP.EdgeDistance
