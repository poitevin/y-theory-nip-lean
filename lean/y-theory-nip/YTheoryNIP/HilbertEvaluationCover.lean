import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Polynomially many codes for Hilbert inner-product evaluations. -/

namespace YTheoryNIP.HilbertEvaluationCover

open scoped RealInnerProductSpace BigOperators

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite sequence of signed correction steps, padded with unused steps. -/
abbrev Code (ι : Type*) (M : ℕ) := Fin M → Option (Bool × ι)

private def update (u : ι → H) (a : ℝ) : Option (Bool × ι) → H
  | none => 0
  | some (false,i) => a • u i
  | some (true,i) => (-a) • u i

private def decode (u : ι → H) (a : ℝ) {M : ℕ} (c : Code ι M) : H :=
  ∑ i, update u a (c i)

private theorem exists_correction (u : ι → H) {R t a : ℝ}
    (hR : 0 < R) (ht : 0 < t) (ha : a = t / R^2) (hu : ∀ i, ‖u i‖ ≤ R)
    (v : H) (i : ι) (hi : t < |⟪v,u i⟫|) :
    ∃ c : Option (Bool × ι), ‖v - update u a c‖ ^ 2 ≤ ‖v‖ ^ 2 - a*t := by
  have ha' : 0 < a := by rw [ha]; positivity
  have hscale : a * R^2 = t := by rw [ha, div_mul_cancel₀ _ (by positivity)]
  have huu : ‖u i‖ ^ 2 ≤ R^2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr (hu i)
  have hsq : a^2 * ‖u i‖^2 ≤ a*t := by
    calc
      _ ≤ a^2 * R^2 := mul_le_mul_of_nonneg_left huu (sq_nonneg _)
      _ = a*t := by rw [← hscale]; ring
  by_cases hsign : 0 ≤ ⟪v,u i⟫
  · refine ⟨some (false,i),?_⟩
    change ‖v - a • u i‖ ^ 2 ≤ _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha'.le, mul_pow]
    rw [abs_of_nonneg hsign] at hi
    nlinarith [mul_le_mul_of_nonneg_left hi.le ha'.le]
  · refine ⟨some (true,i),?_⟩
    change ‖v - (-a) • u i‖ ^ 2 ≤ _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg ha'.le, mul_pow]
    rw [abs_of_neg (lt_of_not_ge hsign)] at hi
    nlinarith [mul_le_mul_of_nonneg_left hi.le ha'.le]

private theorem exists_decode (u : ι → H) {R t a : ℝ}
    (hR : 0 < R) (ht : 0 < t) (ha : a = t / R^2) (hu : ∀ i, ‖u i‖ ≤ R)
    (M : ℕ) (v : H) (h : ‖v‖^2 ≤ (M : ℝ)*(a*t)) :
    ∃ c : Code ι M, ∀ i, |⟪v - decode u a c,u i⟫| ≤ t := by
  classical
  induction M generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using h
    subst v
    refine ⟨fun _ => none,fun i => ?_⟩
    simp [decode, ht.le]
  | succ M ih =>
    by_cases hv : ∀ i, |⟪v,u i⟫| ≤ t
    · exact ⟨fun _ => none,fun i => by simpa [decode,update] using hv i⟩
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      obtain ⟨step,hstep⟩ := exists_correction u hR ht ha hu v i hi
      have hres : ‖v - update u a step‖^2 ≤ (M : ℝ)*(a*t) := by
        push_cast at h
        linarith
      obtain ⟨c,hc⟩ := ih _ hres
      refine ⟨Fin.cons step c,fun i => ?_⟩
      simpa [decode,Fin.sum_univ_succ,sub_sub] using hc i

/-- A common correction count, independent of the Hilbert space and the test family. -/
def correctionCount (R ρ : ℝ) : ℕ :=
  ⌈R^2 / ((ρ/2 / R^2)*(ρ/2))⌉₊

/-- For fixed radius and precision, the cardinality of the code space is
polynomial in the number of test vectors. Equal codes control every
inner-product difference simultaneously. -/
theorem hilbert_code (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (u : ι → H)
    (hu : ∀ i, ‖u i‖ ≤ R) :
    ∃ code : {v : H // ‖v‖ ≤ R} → Code ι (correctionCount R ρ),
      ∀ v w, code v = code w → ∀ i, |⟪v.val,u i⟫ - ⟪w.val,u i⟫| ≤ ρ := by
  classical
  let t := ρ/2
  let a := t / R^2
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : 0 < a*t := by dsimp [a]; positivity
  let M := correctionCount R ρ
  have hM : R^2 ≤ (M : ℝ)*(a*t) := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hc (v : {v : H // ‖v‖ ≤ R}) : ∃ c : Code ι M, ∀ i,
      |⟪v.val - decode u a c,u i⟫| ≤ t :=
    exists_decode u hR ht rfl hu M v.val (((sq_le_sq₀ (norm_nonneg _) hR.le).mpr v.property).trans hM)
  choose code hcode using hc
  refine ⟨code,fun v w hw i => ?_⟩
  have hv := hcode v i
  have hww := hcode w i
  rw [← hw] at hww
  let x := ⟪v.val,u i⟫
  let y := ⟪w.val,u i⟫
  let z := ⟪decode u a (code v),u i⟫
  change |x-y| ≤ ρ
  rw [inner_sub_left] at hv hww
  exact (abs_sub_le x z y).trans (by rw [abs_sub_comm z y]; dsimp [t] at *; linarith)

theorem card_code [Fintype ι] (M : ℕ) :
    Fintype.card (Code ι M) = (2 * Fintype.card ι + 1)^M := by
  simp [Code, Nat.add_comm]

/-- The set of simultaneous evaluations at vectors of norm at most `R`. -/
def evaluationImage (u : ι → H) (R : ℝ) : Set (ι → ℝ) :=
  Set.range (fun v : {v : H // ‖v‖ ≤ R} => fun i => ⟪u i,v.val⟫)

/-- A polynomial-size net of the evaluation image in the supremum metric.
Each center is an evaluation of a vector in the original closed ball. -/
theorem exists_evaluation_net [Fintype ι] (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ)
    (u : ι → H) (hu : ∀ i, ‖u i‖ ≤ R) :
    ∃ centers : Finset (ι → ℝ),
      (↑centers : Set (ι → ℝ)) ⊆ evaluationImage u R ∧
      centers.card ≤ (Fintype.card ι + 2) ^ (2 * correctionCount R ρ) ∧
      ∀ x ∈ evaluationImage u R, ∃ y ∈ centers, dist x y ≤ ρ := by
  classical
  obtain ⟨code,hcode⟩ := hilbert_code R ρ hR hρ u hu
  let rep (c : Set.range code) : {v : H // ‖v‖ ≤ R} := Classical.choose c.property
  have hrep (c : Set.range code) : code (rep c) = c.val := Classical.choose_spec c.property
  let center (c : Set.range code) (i : ι) := ⟪u i,(rep c).val⟫
  letI : Fintype (Set.range code) := Fintype.ofFinite _
  let centers := Finset.univ.image center
  refine ⟨centers,?_,?_,?_⟩
  · intro f hf
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hf
    exact Set.mem_range_self (rep c)
  · calc
      centers.card ≤ Fintype.card (Set.range code) :=
        Finset.card_image_le.trans_eq Finset.card_univ
      _ ≤ Fintype.card (Code ι (correctionCount R ρ)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = (2 * Fintype.card ι + 1) ^ correctionCount R ρ := card_code _
      _ ≤ (Fintype.card ι + 2) ^ (2 * correctionCount R ρ) := by
        rw [pow_mul]
        apply Nat.pow_le_pow_left
        nlinarith [sq_nonneg (Fintype.card ι)]
  · rintro _ ⟨v,rfl⟩
    let c : Set.range code := ⟨code v, Set.mem_range_self v⟩
    refine ⟨center c,Finset.mem_image_of_mem center (Finset.mem_univ c), (dist_pi_le_iff hρ.le).2 ?_⟩
    intro i
    rw [Real.dist_eq]
    change |⟪u i,v.val⟫ - ⟪u i,(rep c).val⟫| ≤ ρ
    rw [← real_inner_comm (u i) v.val,← real_inner_comm (u i) (rep c).val]
    exact hcode v (rep c) (hrep c).symm i

end
end YTheoryNIP.HilbertEvaluationCover
