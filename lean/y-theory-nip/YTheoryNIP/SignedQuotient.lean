import NormFormula.Examples.HalfGraph
import YTheoryNIP.GraphIndices

/-! The concrete signed-vector quotient in Theorem 3.4. -/

namespace YTheoryNIP.SignedQuotient

open NormFormula.HalfGraph CellGraph
open scoped RealInnerProductSpace FirstOrder Classical

noncomputable section

/-- The positive pair vector of a cell, expressed in the concrete Banach space `Y`. -/
def pairVector (p : Cell ℕ) : Y :=
  ⟨(1 / Real.sqrt 2 : ℝ) • (xVector p.row + yVector p.col)⟩

private theorem inner_basis (i j : ℕ) :
    ⟪basisVector i, basisVector j⟫ = if i = j then 1 else 0 := by
  rw [show basisVector i = lp.single 2 i 1 from rfl, lp.inner_single_left]
  rw [basisVector_apply]
  change ((if j = i then 1 else 0) : ℝ) * 1 = _
  simp [eq_comm]

theorem inner_pairVector (p q : Cell ℕ) :
    ⟪(pairVector p).toHilbert, (pairVector q).toHilbert⟫ =
      ((if p.row = q.row then 1 else 0) + (if p.col = q.col then 1 else 0)) / 2 := by
  change ⟪(1 / Real.sqrt 2 : ℝ) • _, (1 / Real.sqrt 2 : ℝ) • _⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.add_fst, WithLp.add_snd, xVector_fst, xVector_snd, yVector_fst, yVector_snd,
    add_zero, zero_add, inner_basis]
  rw [← mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem norm_pairVector (p : Cell ℕ) : ‖(pairVector p).toHilbert‖ = 1 := by
  have h : ⟪(pairVector p).toHilbert, (pairVector p).toHilbert⟫ = 1 := by
    rw [inner_pairVector]
    norm_num
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (pairVector p).toHilbert]

/-- The signed pair vectors as a subtype of the concrete `Y`. -/
def SignedVector := {e : Y // ∃ p : Cell ℕ, e = pairVector p ∨ e = -pairVector p}

theorem norm_signedVector_le_two (e : SignedVector) : ‖e.val‖ ≤ 2 := by
  obtain ⟨p, hp | hp⟩ := e.property
  all_goals
    simp only [hp, norm_neg]
    calc
      ‖pairVector p‖ ≤ Real.sqrt 3 * ‖(pairVector p).toHilbert‖ :=
        Y.norm_le_sqrtThree_mul_hilbert_norm _
      _ ≤ 2 := by
        rw [norm_pairVector, mul_one]
        exact (Real.sqrt_le_iff).2 (by norm_num)

def signSetoid : Setoid SignedVector where
  r e f := e.val = f.val ∨ e.val = -f.val
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro e f (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rintro e f g (h | h) (k | k) <;> rw [h, k] <;> simp

/-- The actual quotient by the two signs, with representatives in `Y`. -/
def SignClass := Quotient signSetoid

def classOf (p : Cell ℕ) : SignClass :=
  Quotient.mk signSetoid ⟨pairVector p, p, Or.inl rfl⟩

private def rawDelta (x y : HilbertSpace) : ℝ := min 1 (min ‖x - y‖ ‖x + y‖)
private def rawMu (x y : HilbertSpace) : ℝ := min 1 (2 * |⟪x, y⟫|)

private theorem rawDelta_neg_left (x y : HilbertSpace) : rawDelta (-x) y = rawDelta x y := by
  have hsub : -x - y = -(x + y) := by abel
  have hadd : -x + y = -(x - y) := by abel
  simp only [rawDelta, hsub, hadd, norm_neg]
  rw [min_comm ‖x + y‖ ‖x - y‖]

private theorem rawDelta_neg_right (x y : HilbertSpace) : rawDelta x (-y) = rawDelta x y := by
  simp only [rawDelta, sub_eq_add_neg, neg_neg]
  rw [min_comm ‖x + y‖ ‖x + -y‖]

/-- The paper's truncated Hilbert distance, descended to the quotient. -/
def delta : SignClass → SignClass → ℝ :=
  Quotient.lift₂ (fun e f : SignedVector => rawDelta e.val.toHilbert f.val.toHilbert)
    (by
      intro e f e' f' he hf
      change e.val = e'.val ∨ e.val = -e'.val at he
      change f.val = f'.val ∨ f.val = -f'.val at hf
      rcases he with he | he <;> rcases hf with hf | hf <;>
        simp [he, hf, rawDelta_neg_left, rawDelta_neg_right])

/-- The paper's sign-invariant incidence predicate, descended to the quotient. -/
def mu : SignClass → SignClass → ℝ :=
  Quotient.lift₂ (fun e f : SignedVector => rawMu e.val.toHilbert f.val.toHilbert)
    (by
      intro e f e' f' he hf
      change e.val = e'.val ∨ e.val = -e'.val at he
      change f.val = f'.val ∨ f.val = -f'.val at hf
      rcases he with he | he <;> rcases hf with hf | hf <;>
        simp only [he, hf, rawMu, Y.toHilbert_neg, inner_neg_left, inner_neg_right, abs_neg])

theorem delta_mk (e f : SignedVector) :
    delta (Quotient.mk signSetoid e) (Quotient.mk signSetoid f) =
      min 1 (min ‖e.val.toHilbert - f.val.toHilbert‖ ‖e.val.toHilbert + f.val.toHilbert‖) :=
  rfl

theorem mu_mk (e f : SignedVector) :
    mu (Quotient.mk signSetoid e) (Quotient.mk signSetoid f) =
      min 1 (2 * |⟪e.val.toHilbert, f.val.toHilbert⟫|) :=
  rfl

theorem delta_classOf (p q : Cell ℕ) :
    delta (classOf p) (classOf q) = if p = q then 0 else 1 := by
  classical
  change rawDelta (pairVector p).toHilbert (pairVector q).toHilbert = _
  split_ifs with hpq
  · subst q
    simp [rawDelta, norm_nonneg]
  · have h := inner_pairVector p q
    have hnonneg : 0 ≤ ⟪(pairVector p).toHilbert, (pairVector q).toHilbert⟫ := by
      rw [h]
      positivity
    have hupper : ⟪(pairVector p).toHilbert, (pairVector q).toHilbert⟫ ≤ 1 / 2 := by
      rw [h]
      split_ifs with hr hc hc
      · exact (hpq (Cell.ext hr hc)).elim
      all_goals norm_num
    have hsub := norm_sub_sq_real (pairVector p).toHilbert (pairVector q).toHilbert
    have hadd := norm_add_sq_real (pairVector p).toHilbert (pairVector q).toHilbert
    rw [norm_pairVector, norm_pairVector] at hsub hadd
    have h₁ : 1 ≤ ‖(pairVector p).toHilbert - (pairVector q).toHilbert‖ := by
      nlinarith [norm_nonneg ((pairVector p).toHilbert - (pairVector q).toHilbert)]
    have h₂ : 1 ≤ ‖(pairVector p).toHilbert + (pairVector q).toHilbert‖ := by
      nlinarith [norm_nonneg ((pairVector p).toHilbert + (pairVector q).toHilbert)]
    exact min_eq_left (le_min h₁ h₂)

theorem classOf_bijective : Function.Bijective classOf := by
  constructor
  · intro p q h
    classical
    by_contra hpq
    have hd := delta_classOf p q
    rw [if_neg hpq, h, delta_classOf, if_pos rfl] at hd
    norm_num at hd
  · intro c
    induction c using Quotient.inductionOn with
    | _ e =>
      obtain ⟨p, hp | hp⟩ := e.property
      · exact ⟨p, Quotient.sound (Or.inl hp.symm)⟩
      · refine ⟨p, Quotient.sound (Or.inr ?_)⟩
        change pairVector p = -e.val
        rw [hp, neg_neg]

theorem delta_eq_discrete (e f : SignClass) :
    delta e f = if e = f then 0 else 1 := by
  obtain ⟨p, rfl⟩ := classOf_bijective.surjective e
  obtain ⟨q, rfl⟩ := classOf_bijective.surjective f
  rw [delta_classOf]
  rw [classOf_bijective.injective.eq_iff]

theorem delta_eq_one_iff (e f : SignClass) : delta e f = 1 ↔ e ≠ f := by
  by_cases h : e = f <;> simp [delta_eq_discrete, h]

theorem mu_classOf (p q : Cell ℕ) :
    mu (classOf p) (classOf q) = if p.row = q.row ∨ p.col = q.col then 1 else 0 := by
  change rawMu (pairVector p).toHilbert (pairVector q).toHilbert = _
  rw [rawMu, inner_pairVector]
  by_cases hr : p.row = q.row <;> by_cases hc : p.col = q.col <;> norm_num [hr, hc]

theorem mu_classOf_eq_one_iff (p q : Cell ℕ) :
    mu (classOf p) (classOf q) = 1 ↔ Parallel p q := by
  rw [mu_classOf]
  by_cases h : p.row = q.row ∨ p.col = q.col <;> norm_num [Parallel, h]

theorem mu_self (e : SignClass) : mu e e = 1 := by
  obtain ⟨p, rfl⟩ := classOf_bijective.surjective e
  exact (mu_classOf_eq_one_iff p p).mpr (parallel_refl p)

instance classStructure : language.Structure SignClass where
  funMap f := nomatch f
  RelMap
    | .parallel, xs => mu (xs 0) (xs 1) = 1

/-- The identification with the cell graph is an isomorphism of first-order structures. -/
def graphEquiv : Cell ℕ ≃[language] SignClass where
  toEquiv := Equiv.ofBijective classOf classOf_bijective
  map_fun' f := nomatch f
  map_rel' := by
    intro n r xs
    cases r
    exact mu_classOf_eq_one_iff (xs 0) (xs 1)

/-- This transports all the formulas of Lemma 3.3 along the same graph isomorphism. -/
theorem realize_on_classes {α : Type*} (φ : language.Formula α) (v : α → Cell ℕ) :
    φ.Realize (classOf ∘ v) ↔ φ.Realize v :=
  FirstOrder.Language.StrongHomClass.realize_formula graphEquiv φ

end
end YTheoryNIP.SignedQuotient
