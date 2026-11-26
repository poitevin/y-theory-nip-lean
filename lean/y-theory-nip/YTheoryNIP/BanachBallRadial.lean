import YTheoryNIP.EdgeDistance
import NormFormula.Analytic.SeminormRenorm

/-! Radial projection and definable restriction for augmented-norm balls. -/

namespace YTheoryNIP.BanachBallRadial

open ContinuousLogic Filter Set NormFormula
open scoped Topology

noncomputable section

/-- Closure step for a transferred radial projection estimate. The
approximating points need only satisfy the one-sided distance bound. -/
theorem exists_zero_near {A : Type*} [PseudoMetricSpace A] [CompleteSpace A]
    (d : A → ℝ) (hd : ∀ x, 0 ≤ d x) (hc : Continuous d)
    (h : ∀ x δ, 0 < δ → ∃ y : A, d y < δ ∧ dist x y < d x + δ)
    (x : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : A, d y = 0 ∧ dist x y < d x + ε := by
  let c := ε / 8
  have hc' : 0 < c := by dsimp [c]; positivity
  let err (n : ℕ) := c / 2 ^ n
  have hpos (n : ℕ) : 0 < err n := by dsimp [err]; positivity
  let next (n : ℕ) (y : A) := Classical.choose (h y (err n) (hpos n))
  let seq (n : ℕ) : A := Nat.rec x next n
  have hs (n : ℕ) : d (seq (n+1)) < err n ∧ dist (seq n) (seq (n+1)) < d (seq n) + err n :=
    Classical.choose_spec (h (seq n) (err n) (hpos n))
  let tail (n : ℕ) := seq (n+1)
  have hstep (n : ℕ) : dist (tail n) (tail (n+1)) ≤ (3*c)/2/2^n := by
    calc
      _ ≤ d (seq (n+1)) + err (n+1) := (hs (n+1)).2.le
      _ ≤ err n + err (n+1) := add_le_add_left (hs n).1.le _
      _ = _ := by simp only [err,pow_succ]; ring
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hstep)
  have herr : Tendsto err atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [err,inv_pow,div_eq_mul_inv,mul_zero] using tendsto_const_nhds.mul hp
  have hdy : Tendsto (d ∘ tail) atTop (𝓝 0) :=
    squeeze_zero (fun n => hd (tail n)) (fun n => (hs n).1.le) herr
  refine ⟨y,tendsto_nhds_unique ((hc.continuousAt.tendsto).comp hy) hdy,?_⟩
  have hfirst : dist x (tail 0) < d x + c := by
    simpa [seq,tail,err] using (hs 0).2
  have hrest : dist (tail 0) y ≤ 3*c := dist_le_of_le_geometric_two_of_tendsto₀ hstep hy
  dsimp [c] at hfirst hrest
  linarith [dist_triangle x (tail 0) y]

/-- A one-metric penalty estimate for an arbitrary nonnegative predicate
with near-zero witnesses. -/
theorem penalty_bounds_of_near {A : Type*} [PseudoMetricSpace A] [Nonempty A]
    (d : A → ℝ) (hd : ∀ x, 0 ≤ d x) (hne : Nonempty {x // d x = 0})
    (hnear : ∀ x δ, d x < δ → ∃ y, d y = 0 ∧ dist x y < δ)
    (ψ : A → TruthValue) (ω : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (hω₀ : 0 ≤ ω (1 / n))
    (hω : ∀ x y, dist x y ≤ 1 / (n : ℝ) → |(ψ x : ℝ) - (ψ y : ℝ)| ≤ ω (1 / n)) :
    let r := ⨅ x : {x // d x = 0}, (ψ x.val : ℝ)
    0 ≤ r - EdgeDistance.penalizedInf d ψ n ∧
      r - EdgeDistance.penalizedInf d ψ n ≤ ω (1 / n) := by
  letI := hne
  let r := ⨅ x : {x // d x = 0}, (ψ x.val : ℝ)
  have hr (x : {x // d x = 0}) : r ≤ ψ x.val :=
    ciInf_le (bddBelow_truthValueCoeRange fun x : {x // d x = 0} => ψ x.val) x
  have hb : BddBelow (range fun x => min 1 ((ψ x : ℝ) + n * d x)) :=
    ⟨0, by
      rintro _ ⟨x,rfl⟩
      exact le_min zero_le_one (add_nonneg (ψ x).property.1
        (mul_nonneg (by positivity) (hd x)))⟩
  change 0 ≤ r - EdgeDistance.penalizedInf d ψ n ∧
    r - EdgeDistance.penalizedInf d ψ n ≤ ω (1 / n)
  constructor
  · apply sub_nonneg.mpr
    apply le_ciInf
    intro x
    simpa [EdgeDistance.penalizedInf, x.property, min_eq_right (ψ x.val).property.2]
      using ciInf_le hb x.val
  · rw [sub_le_comm, EdgeDistance.penalizedInf]
    apply le_ciInf
    intro x
    let e := Classical.choice hne
    have h₁ := (hr e).trans (ψ e.val).property.2
    apply le_min (by linarith)
    by_cases hx : d x < 1 / (n : ℝ)
    · obtain ⟨y,hy,hxy⟩ := hnear x _ hx
      linarith [hr ⟨y,hy⟩, (abs_le.mp (hω x y hxy.le)).1,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hd x)]
    · have h := (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp (le_of_not_gt hx)
      linarith [(ψ x).property.1]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (q : Seminorm ℝ H)

/-- Norm excess above a fixed radius in the augmented norm. -/
def excess (R : ℝ) (x : H) : ℝ := max 0 (augmentedNorm q x - R)

/-- The radial retraction onto the augmented ball, with the radius-zero case
included. -/
def project (R : ℝ) (x : H) : H :=
  if augmentedNorm q x ≤ R then x else (R / augmentedNorm q x) • x

theorem excess_eq_zero_iff (R : ℝ) (x : H) :
    excess q R x = 0 ↔ augmentedNorm q x ≤ R := by
  unfold excess
  constructor
  · intro h
    linarith [le_max_right 0 (augmentedNorm q x - R)]
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

theorem norm_project_le {R : ℝ} (hR : 0 ≤ R) (x : H) :
    augmentedNorm q (project q R x) ≤ R := by
  unfold project
  split_ifs with h
  · exact h
  · have hNx := hR.trans_lt (lt_of_not_ge h)
    rw [augmentedNorm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hNx.le),
      div_mul_cancel₀ _ hNx.ne']

/-- The projection moves by the norm excess in the augmented metric. -/
theorem augmentedNorm_sub_project {R : ℝ} (hR : 0 ≤ R) (x : H) :
    augmentedNorm q (x - project q R x) = excess q R x := by
  unfold project excess
  split_ifs with h
  · rw [sub_self, show augmentedNorm q 0 = 0 from map_zero (augmentedSeminorm q),
      max_eq_left (sub_nonpos.mpr h)]
  · have hlt := lt_of_not_ge h
    have hNx := hR.trans_lt hlt
    rw [show x - (R / augmentedNorm q x) • x = (1 - R / augmentedNorm q x) • x by
      rw [sub_smul, one_smul], augmentedNorm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one₀ hNx).mpr hlt.le)),
      max_eq_right (sub_nonneg.mpr hlt.le), sub_mul, one_mul, div_mul_cancel₀ _ hNx.ne']

/-- The Hilbert distance estimate used in the penalty argument. -/
theorem dist_project_le {R : ℝ} (hR : 0 ≤ R) (x : H) :
    dist x (project q R x) ≤ excess q R x := by
  rw [dist_eq_norm, ← augmentedNorm_sub_project q hR]
  exact norm_le_augmentedNorm q _

theorem norm_project_le_radius {R : ℝ} (hR : 0 ≤ R) (x : H) :
    ‖project q R x‖ ≤ R :=
  (norm_le_augmentedNorm q _).trans (norm_project_le q hR x)

abbrev BallSubset (R : ℝ) := {x : H // ‖x‖ ≤ R}

def projectBall {R : ℝ} (hR : 0 ≤ R) (x : BallSubset (H := H) R) :
    BallSubset (H := H) R :=
  ⟨project q R x.val, norm_project_le_radius q hR _⟩

theorem excess_projectBall {R : ℝ} (hR : 0 ≤ R) (x : BallSubset (H := H) R) :
    excess q R (projectBall q hR x).val = 0 :=
  (excess_eq_zero_iff _ _ _).mpr (norm_project_le q hR _)

/-- Definable restriction estimate with one Hilbert-metric modulus. The
error is evaluated at 1/n and is independent of the Hilbert model. -/
theorem penalty_bounds {R : ℝ} (hR : 0 ≤ R)
    (ψ : BallSubset (H := H) R → TruthValue) (ω : ℝ → ℝ)
    (n : ℕ) (hn : 0 < n) (hω₀ : 0 ≤ ω (1 / n))
    (hω : ∀ x y, dist x y ≤ 1 / (n : ℝ) → |(ψ x : ℝ) - (ψ y : ℝ)| ≤ ω (1 / n)) :
    let r := ⨅ x : {x : BallSubset (H := H) R // excess q R x.val = 0}, (ψ x.val : ℝ)
    0 ≤ r - EdgeDistance.penalizedInf (fun x => excess q R x.val) ψ n ∧
      r - EdgeDistance.penalizedInf (fun x => excess q R x.val) ψ n ≤ ω (1 / n) := by
  let zero : BallSubset (H := H) R := ⟨0, by simpa using hR⟩
  letI : Nonempty (BallSubset (H := H) R) := ⟨zero⟩
  apply penalty_bounds_of_near (fun x : BallSubset (H := H) R => excess q R x.val)
    (fun _ => le_max_left _ _)
    ⟨⟨projectBall q hR zero,excess_projectBall q hR zero⟩⟩ _ ψ ω n hn hω₀ hω
  intro x δ hx
  exact ⟨projectBall q hR x,excess_projectBall q hR x,
    (dist_project_le q hR x.val).trans_lt hx⟩

/-- Radially projecting a family of approximate ball representatives keeps
its Hilbert ultralimit class. Stated for any filter on the index set. -/
theorem tendsto_dist_project_zero {Ω : Type*} {f : Filter Ω}
    {R : ℝ} (hR : 0 ≤ R) (x : Ω → H)
    (h : Tendsto (fun i => excess q R (x i)) f (𝓝 0)) :
    Tendsto (fun i => dist (x i) (project q R (x i))) f (𝓝 0) :=
  squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_project_le q hR _) h

end
end YTheoryNIP.BanachBallRadial
