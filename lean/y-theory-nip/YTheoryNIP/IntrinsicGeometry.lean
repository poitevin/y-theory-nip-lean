import NormFormula.Examples.HalfGraph
import Mathlib.Order.SuccPred.Basic

/-! The concrete second-difference calculation of Lemma 3.1. -/

namespace YTheoryNIP.IntrinsicGeometry

open NormFormula
open scoped ENNReal NNReal RealInnerProductSpace
open Filter Set

noncomputable section

set_option maxHeartbeats 350000

section SecondDifference

/-- The symmetric second-difference quotient for a given real-valued norm. -/
def secondDifference {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) (t : ℝ) (z x : E) : ℝ :=
  (N (z + t • x) ^ 2 + N (z - t • x) ^ 2 - 2 * N z ^ 2) / (2 * t ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem secondDifference_augmented (q : Seminorm ℝ E) {t : ℝ} (ht : t ≠ 0) (z x : E) :
    secondDifference (augmentedNorm q) t z x =
      ‖x‖ ^ 2 + (q (z + t • x) ^ 2 + q (z - t • x) ^ 2 - 2 * q z ^ 2) / (2 * t ^ 2) := by
  simp only [secondDifference, augmentedNorm_sq, norm_add_sq_real, norm_sub_sq_real]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem le_secondDifference (q : Seminorm ℝ E) {t : ℝ} (ht : t ≠ 0) (z x : E) :
    ‖x‖ ^ 2 ≤ secondDifference (augmentedNorm q) t z x := by
  have hmid := seminorm_midpoint_sq_le q (z + t • x) (z - t • x)
  have hz : (1 / 2 : ℝ) • ((z + t • x) + (z - t • x)) = z := by module
  rw [hz] at hmid
  rw [secondDifference_augmented q ht]
  exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))

private theorem secondDifference_of_dominant (q : Seminorm ℝ E) {t a : ℝ}
    (ht : t ≠ 0) (z x : E) (hz : q z = 2)
    (hplus : q (z + t • x) = 2 + t * a) (hminus : q (z - t • x) = 2 - t * a) :
    secondDifference (augmentedNorm q) t z x = ‖x‖ ^ 2 + a ^ 2 := by
  rw [secondDifference_augmented q ht, hz, hplus, hminus]
  field_simp
  ring

end SecondDifference

/-- The two Hilbert coordinate factors, before the renorming. -/
abbrev Coordinates (I : Type*) := WithLp 2 (lp (fun _ : I => ℝ) 2 × lp (fun _ : I => ℝ) 2)

/-- The Hilbert sum also includes the arbitrary real Hilbert factor. -/
abbrev Space (I K : Type*) := WithLp 2 (Coordinates I × K)

section Coordinates

variable {I K : Type*} [LinearOrder I] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

abbrev Pair (I : Type*) [LT I] := {p : I × I // p.1 < p.2}

/-- The coordinate sum corresponding to a cell. -/
def coordinate (p : Pair I) (x : Space I K) : ℝ :=
  x.fst.fst p.val.1 + x.fst.snd p.val.2

omit [InnerProductSpace ℝ K] in
@[simp] theorem coordinate_add (p : Pair I) (x y : Space I K) :
    coordinate p (x + y) = coordinate p x + coordinate p y := by
  simp only [coordinate, WithLp.add_fst, WithLp.add_snd, lp.coeFn_add, Pi.add_apply]
  ring

omit [InnerProductSpace ℝ K] in
@[simp] theorem coordinate_sub (p : Pair I) (x y : Space I K) :
    coordinate p (x - y) = coordinate p x - coordinate p y := by
  simp only [coordinate, WithLp.sub_fst, WithLp.sub_snd, lp.coeFn_sub, Pi.sub_apply]
  ring

@[simp] theorem coordinate_smul (p : Pair I) (t : ℝ) (x : Space I K) :
    coordinate p (t • x) = t * coordinate p x := by
  simp [coordinate, lp.coeFn_smul, Pi.smul_apply, mul_add]

private def coordinateSeminorm (p : Pair I) : Seminorm ℝ (Space I K) :=
  Seminorm.of (fun x => |coordinate p x|)
    (fun x y => by simpa using abs_add_le (coordinate p x) (coordinate p y))
    (fun t x => by simp [abs_mul, Real.norm_eq_abs])

private theorem coordinateSeminorm_le (p : Pair I) (x : Space I K) :
    coordinateSeminorm p x ≤ (2 : ℝ) * ‖x‖ := by
  change |coordinate p x| ≤ _
  have hrow := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x.fst.fst p.val.1
  have hcol := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x.fst.snd p.val.2
  have hr := (hrow.trans (WithLp.norm_fst_le _ x.fst)).trans (WithLp.norm_fst_le _ x)
  have hc := (hcol.trans (WithLp.norm_snd_le _ x.fst)).trans (WithLp.norm_fst_le _ x)
  rw [Real.norm_eq_abs] at hr hc
  unfold coordinate
  linarith [abs_add_le (x.fst.fst p.val.1) (x.fst.snd p.val.2)]

private theorem coordinateSeminorm_bddAbove :
    BddAbove (range (coordinateSeminorm (I := I) (K := K))) := by
  refine ⟨(2 : ℝ≥0) • normSeminorm ℝ (Space I K), ?_⟩
  rintro _ ⟨p, rfl⟩ x
  exact coordinateSeminorm_le p x

/-- The paper's supremum seminorm, ignoring the Hilbert summand. -/
def q : Seminorm ℝ (Space I K) := ⨆ p : Pair I, coordinateSeminorm p

theorem q_apply (x : Space I K) :
    q x = ⨆ p : Pair I, |coordinate p x| := by
  rw [q, Seminorm.iSup_apply (p := coordinateSeminorm (I := I) (K := K)) coordinateSeminorm_bddAbove]
  rfl

theorem abs_coordinate_le_q (p : Pair I) (x : Space I K) : |coordinate p x| ≤ q x :=
  (le_ciSup (f := coordinateSeminorm (I := I) (K := K)) coordinateSeminorm_bddAbove p) x

/-- The norm in the paper on the full product, restricted below to the zero-column slice. -/
def banachNorm (x : Space I K) : ℝ := augmentedNorm q x

/-- The unnormalized pair vector used as a probe in the symmetric difference. -/
def probe (p : Pair I) : Space I K :=
  WithLp.toLp 2 (WithLp.toLp 2 (lp.single 2 p.val.1 1, lp.single 2 p.val.2 1), 0)

omit [InnerProductSpace ℝ K] in
theorem coordinate_probe (p a : Pair I) :
    coordinate a (probe (K := K) p) =
      (if a.val.1 = p.val.1 then 1 else 0) + (if a.val.2 = p.val.2 then 1 else 0) := by
  simp [coordinate, probe, WithLp.fst, WithLp.snd, Pi.single_apply]

omit [InnerProductSpace ℝ K] in
private theorem abs_coordinate_probe_le_one {p a : Pair I} (hne : a ≠ p) :
    |coordinate a (probe (K := K) p)| ≤ 1 := by
  rw [coordinate_probe]
  by_cases hrow : a.val.1 = p.val.1 <;> by_cases hcol : a.val.2 = p.val.2
  · exact (hne (Subtype.ext (Prod.ext hrow hcol))).elim
  all_goals norm_num [hrow, hcol]

theorem q_probe (p : Pair I) : q (probe (K := K) p) = 2 := by
  letI : Nonempty (Pair I) := ⟨p⟩
  have hlo := abs_coordinate_le_q p (probe (K := K) p)
  rw [coordinate_probe] at hlo
  norm_num at hlo
  refine le_antisymm ?_ hlo
  rw [q_apply]
  apply ciSup_le
  intro a
  by_cases ha : a = p
  · subst a
    rw [coordinate_probe]
    norm_num
  · exact (abs_coordinate_probe_le_one (K := K) ha).trans (by norm_num)

theorem banachNorm_probe_le_three (p : Pair I) : banachNorm (probe (K := K) p) ≤ 3 := by
  change augmentedNorm q (probe (K := K) p) ≤ _
  rw [augmentedNorm, Real.sqrt_le_iff, q_probe]
  have hn : ‖probe (K := K) p‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.toLp 2 (lp.single 2 p.val.1 (1 : ℝ), lp.single 2 p.val.2 (1 : ℝ)) :
      Coordinates I)‖ ^ 2 + ‖(0 : K)‖ ^ 2 = 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    norm_num [WithLp.fst, WithLp.snd, lp.norm_single]
  rw [hn]
  norm_num

/-- The perturbed probe still attains the coordinate supremum at the same cell. -/
theorem q_probe_add (p : Pair I) (v : Space I K) (hv : q v ≤ 1 / 4) :
    q (probe p + v) = 2 + coordinate p v := by
  letI : Nonempty (Pair I) := ⟨p⟩
  have hnear : 7 / 4 ≤ 2 + coordinate p v := by
    have h := (abs_le.mp ((abs_coordinate_le_q p v).trans hv)).1
    linarith
  have hmain : |coordinate p (probe p + v)| = 2 + coordinate p v := by
    rw [coordinate_add, coordinate_probe]
    simp only [if_true]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, abs_of_nonneg (by linarith)]
  refine le_antisymm ?_ (hmain ▸ abs_coordinate_le_q p (probe p + v))
  rw [q_apply]
  apply ciSup_le
  intro a
  by_cases ha : a = p
  · simpa only [ha] using hmain.le
  rw [coordinate_add]
  calc
    _ ≤ |coordinate a (probe p : Space I K)| + |coordinate a v| := abs_add_le _ _
    _ ≤ 1 + 1 / 4 := add_le_add (abs_coordinate_probe_le_one ha)
      ((abs_coordinate_le_q a v).trans hv)
    _ ≤ _ := by linarith

theorem secondDifference_probe (p : Pair I) (x : Space I K) {t : ℝ}
    (ht : t ≠ 0) (hsmall : |t| * q x ≤ 1 / 4) :
    secondDifference (augmentedNorm (q (I := I) (K := K))) t (probe p) x =
      ‖x‖ ^ 2 + coordinate p x ^ 2 := by
  let Q : Seminorm ℝ (Space I K) := q
  let z : Space I K := probe p
  have hscaled (a : ℝ) : Q (a • x) = |a| * Q x := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
  have hplus : Q (z + t • x) = 2 + t * coordinate p x := by
    have h := q_probe_add p (t • x) ((hscaled t).trans_le hsmall)
    rw [coordinate_smul] at h
    exact h
  have hminus : Q (z - t • x) = 2 - t * coordinate p x := by
    have hsmall' : Q ((-t) • x) ≤ 1 / 4 := by
      rw [hscaled, abs_neg]
      exact hsmall
    have h := q_probe_add p ((-t) • x) hsmall'
    rw [coordinate_smul, neg_mul, neg_smul] at h
    simpa only [sub_eq_add_neg] using h
  exact secondDifference_of_dominant Q ht z x (q_probe p) hplus hminus

end Coordinates

section Chain

variable {I K : Type*} [LinearOrder I] [OrderBot I] [SuccOrder I] [NoMaxOrder I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The initial successor chain, indexed from the least element. -/
def chain : ℕ → I
  | 0 => ⊥
  | n + 1 => Order.succ (chain n)

theorem chain_strictMono : StrictMono (chain (I := I)) :=
  strictMono_nat_of_lt_succ (fun n => Order.lt_succ (chain n))

def chainPair (n : ℕ) : Pair I :=
  ⟨(chain n, chain (n + 1)), chain_strictMono (Nat.lt_succ_self n)⟩

omit [LinearOrder I] [OrderBot I] [SuccOrder I] [NoMaxOrder I] in
theorem tendsto_coordinate_zero (v : lp (fun _ : I => ℝ) 2) {i : ℕ → I}
    (hi : Function.Injective i) : Tendsto (fun n => v (i n)) atTop (nhds 0) := by
  have hs := (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs' : Summable (fun j => ‖v j‖ ^ (2 : ℕ)) := by
    simpa [Real.rpow_natCast] using hs
  have h := (hs'.comp_injective hi).tendsto_atTop_zero
  have h' := h.sqrt
  simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h'
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h'

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] in
theorem tendsto_chainCoordinate_zero (x : Space I K) :
    Tendsto (fun n => coordinate (chainPair n) x) atTop (nhds 0) := by
  have hr := tendsto_coordinate_zero x.fst.fst chain_strictMono.injective
  have hc := tendsto_coordinate_zero x.fst.snd
    (chain_strictMono.injective.comp Nat.succ_injective)
  simpa [coordinate, chainPair] using hr.add hc

/-- The optional slice condition is imposed on every probe, so the argument works
    on the zero-column slice and on the full space. -/
theorem inf_secondDifference_of_probes (D : Set (Space I K))
    (hD : ∀ n : ℕ, probe (chainPair n) ∈ D) {R : ℝ} (hR : 0 < R)
    (x : Space I K) (hx : banachNorm x ≤ R) :
    (⨅ z : {z : Space I K // z ∈ D ∧ banachNorm z ≤ 3},
      secondDifference (E := Space I K) banachNorm (1 / (4 * R)) z.val x) = ‖x‖ ^ 2 := by
  let t := 1 / (4 * R)
  have ht : 0 < t := by positivity
  let z (n : ℕ) : {z : Space I K // z ∈ D ∧ banachNorm z ≤ 3} :=
    ⟨probe (chainPair n), hD n, banachNorm_probe_le_three _⟩
  letI : Nonempty {z : Space I K // z ∈ D ∧ banachNorm z ≤ 3} := ⟨z 0⟩
  have hsmall : |t| * q x ≤ 1 / 4 := by
    rw [abs_of_pos ht]
    calc
      t * q x ≤ t * R :=
        mul_le_mul_of_nonneg_left ((seminorm_le_augmentedNorm q x).trans hx) ht.le
      _ = 1 / 4 := by dsimp [t]; field_simp
  change (⨅ w : {z : Space I K // z ∈ D ∧ banachNorm z ≤ 3},
    secondDifference (augmentedNorm (q (I := I) (K := K))) t w.val x) = ‖x‖ ^ 2
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (f := fun w :
    {z : Space I K // z ∈ D ∧ banachNorm z ≤ 3} =>
      secondDifference (augmentedNorm (q (I := I) (K := K))) t w.val x) ?_ ?_
  · intro w
    change ‖x‖ ^ 2 ≤ secondDifference (augmentedNorm q) t w.val x
    exact le_secondDifference (E := Space I K) q (t := t) ht.ne' w.val x
  · intro b hb
    have hlim : Tendsto (fun n => ‖x‖ ^ 2 + coordinate (chainPair n) x ^ 2) atTop
        (nhds (‖x‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add ((tendsto_chainCoordinate_zero x).pow 2)
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hb).exists
    exact ⟨z n, (secondDifference_probe (chainPair n) x ht.ne' hsmall).trans_lt hn⟩

/-- The ball of the manuscript's zero-column renorming summed with the Hilbert factor. -/
def Ball (I K : Type*) [LinearOrder I] [OrderBot I] [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (R : ℝ) :=
  {x : Space I K // x.fst.snd ⊥ = 0 ∧ banachNorm x ≤ R}

/-- Equation (12), in the manuscript's concrete space. Real positive radii suffice. -/
theorem inf_secondDifference {R : ℝ} (hR : 0 < R) (x : Ball I K R) :
    (⨅ z : Ball I K 3, secondDifference banachNorm (1 / (4 * R)) z.val x.val) =
      ‖x.val‖ ^ 2 := by
  apply inf_secondDifference_of_probes (D := {z | z.fst.snd ⊥ = 0}) _ hR _ x.property.2
  intro n
  have hn : (⊥ : I) ≠ chain (n + 1) :=
    (bot_lt_of_lt ((chainPair (I := I) n).property)).ne
  change (lp.single (E := fun _ : I => ℝ) 2 (chain (n + 1)) 1) ⊥ = 0
  exact lp.single_apply_ne _ _ _ hn

end Chain

section NaturalModel

open NormFormula.HalfGraph

private def liftY (x : Y) : Space ℕ ℝ := WithLp.toLp 2 (x.toHilbert, 0)

private theorem norm_liftY_sq (x : Y) : ‖liftY x‖ ^ 2 = ‖x.toHilbert‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.toHilbert‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
  simp

private theorem banachNorm_liftY (x : Y) : banachNorm (liftY x) = ‖x‖ := by
  change augmentedNorm q (liftY x) = ‖x‖
  rw [Y.norm_def, yNorm, augmentedNorm, augmentedNorm, norm_liftY_sq]
  have hq : q (liftY x) = qSeminorm x.toHilbert := by
    rw [q_apply, qSeminorm_apply]
    rfl
  rw [hq]

private theorem secondDifference_liftY (t : ℝ) (z x : Y) :
    secondDifference (E := Space ℕ ℝ) banachNorm t (liftY z) (liftY x) =
      secondDifference (fun y : Y => ‖y‖) t z x := by
  have hplus : liftY z + t • liftY x = liftY (z + t • x) := by
    apply WithLp.ofLp_injective 2
    change (z.toHilbert + t • x.toHilbert, (0 : ℝ) + t • 0) =
      ((z + t • x).toHilbert, 0)
    simp
  have hminus : liftY z - t • liftY x = liftY (z - t • x) := by
    apply WithLp.ofLp_injective 2
    change (z.toHilbert - t • x.toHilbert, (0 : ℝ) - t • 0) =
      ((z - t • x).toHilbert, 0)
    simp [sub_eq_add_neg]
  simp only [secondDifference, hplus, hminus, banachNorm_liftY]

theorem le_secondDifference_Y {t : ℝ} (ht : t ≠ 0) (z x : Y) :
    ‖x.toHilbert‖ ^ 2 ≤ secondDifference (fun y : Y => ‖y‖) t z x := by
  calc
    ‖x.toHilbert‖ ^ 2 = ‖liftY x‖ ^ 2 := (norm_liftY_sq x).symm
    _ ≤ secondDifference (augmentedNorm (q (I := ℕ) (K := ℝ))) t (liftY z) (liftY x) :=
      le_secondDifference (E := Space ℕ ℝ) q ht (liftY z) (liftY x)
    _ = _ := secondDifference_liftY t z x

/-- Equation (12) on the actual natural-number-indexed Banach space `Y`. -/
theorem inf_secondDifference_Y {R : ℝ} (hR : 0 < R) (x : Y) (hx : ‖x‖ ≤ R) :
    (⨅ z : {z : Y // ‖z‖ ≤ 3},
      secondDifference (fun y : Y => ‖y‖) (1 / (4 * R)) z.val x) = ‖x.toHilbert‖ ^ 2 := by
  let t := 1 / (4 * R)
  have ht : 0 < t := by positivity
  letI : Nonempty {z : Y // ‖z‖ ≤ 3} := ⟨⟨0, by simp⟩⟩
  have hsmall : |t| * q (liftY x) ≤ 1 / 4 := by
    rw [abs_of_pos ht]
    calc
      t * q (liftY x) ≤ t * R := by
        apply mul_le_mul_of_nonneg_left _ ht.le
        exact (seminorm_le_augmentedNorm q (liftY x)).trans ((banachNorm_liftY x).symm ▸ hx)
      _ = 1 / 4 := by dsimp [t]; field_simp
  apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact fun z => le_secondDifference_Y ht.ne' z.val x
  · intro b hb
    have hlim : Tendsto (fun n => ‖x.toHilbert‖ ^ 2 +
        coordinate (chainPair n) (liftY x) ^ 2) atTop (nhds (‖x.toHilbert‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add ((tendsto_chainCoordinate_zero (liftY x)).pow 2)
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hb).exists
    let z : Y := ⟨(probe (K := ℝ) (chainPair n)).fst⟩
    have hz : liftY z = probe (chainPair n) := rfl
    refine ⟨⟨z, ?_⟩, ?_⟩
    · rw [← banachNorm_liftY, hz]
      exact banachNorm_probe_le_three _
    · calc
        secondDifference (fun y : Y => ‖y‖) t z x =
          secondDifference (augmentedNorm (q (I := ℕ) (K := ℝ))) t (probe (chainPair n))
            (liftY x) := by
          have h := (secondDifference_liftY t z x).symm
          rw [hz] at h
          exact h
        _ = ‖(liftY x)‖ ^ 2 + coordinate (chainPair n) (liftY x) ^ 2 :=
          secondDifference_probe (chainPair n) (liftY x) ht.ne' hsmall
        _ < b := by rwa [norm_liftY_sq]

end NaturalModel

end
end YTheoryNIP.IntrinsicGeometry
