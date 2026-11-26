import YTheoryNIP.StepOneCells
import YTheoryNIP.OrderInterpretation
import YTheoryNIP.IntrinsicGeometry
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic

/-! Step 1 after the ambient graph and its signed representatives have been identified. -/

namespace YTheoryNIP.StepOne

open FirstOrder CellGraph OrderRelativization Filter
open scoped FirstOrder RealInnerProductSpace

noncomputable section

variable {I : Type*} [LinearOrder I] [OrderBot I] [SuccOrder I] [NoMaxOrder I]

/-- The given elementary embedding induces this elementary cell map once the
ambient intrinsic quotient has been identified with the cell graph. -/
def ambientCellEmbedding {M Z : IntrinsicFormula.SecondBallModel.{0}}
    (f : ContinuousLogic.ElementaryEmbedding M.pre Z.pre)
    (iso : IntrinsicFormula.IntrinsicSignClass Z ≃[CellGraph.language] Cell I) :
    IntrinsicFormula.IntrinsicSignClass M ↪ₑ[CellGraph.language] Cell I :=
  iso.toElementaryEmbedding.comp (IntrinsicFormula.quotientElementaryEmbedding f)

section Vectors

variable {A H : Type*} [CellGraph.language.Structure A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (f : A ↪ₑ[CellGraph.language] Cell I) (S : Submodule ℝ H) (E F : I → H)

/-- The positive choice of signed pair representative. -/
def signedPair (e : Cell I) : H := (1 / Real.sqrt 2 : ℝ) • (E e.row + F e.col)

/-- All recovered signed vectors, as a set in the ambient Hilbert space. -/
def signedPairsOver (J : Set I) : Set H :=
  {x | ∃ e : Cell I, e.row ∈ J ∧ e.col ∈ J ∧ (x = signedPair E F e ∨ x = -signedPair E F e)}

omit [OrderBot I] [SuccOrder I] [NoMaxOrder I] in
private theorem recovers_sum
    (himage : ∀ e : Cell I, e ∈ Set.range f → signedPair E F e ∈ S)
    (e : Cell I) (he : e ∈ Set.range f) : E e.row + F e.col ∈ S := by
  have h := S.smul_mem (Real.sqrt 2) (himage e he)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  simpa [signedPair, smul_smul, hs] using h

private theorem chain_mem_recoveredIndices (n : ℕ) :
    IntrinsicGeometry.chain (I := I) n ∈ recoveredIndices f := by
  induction n with
  | zero => exact bot_mem_recoveredIndices f
  | succ n hn => exact succ_mem_recoveredIndices f hn

/-- The sequence averages the first n positive pair vectors after multiplying
by √2. At n = 0 the value is the empty average. -/
def rowAverage (n : ℕ) : H :=
  (1 / (n : ℝ)) • ∑ k ∈ Finset.range n, (E ⊥ + F (IntrinsicGeometry.chain (k + 1)))

theorem rowAverage_mem (himage : ∀ e : Cell I, e ∈ Set.range f → signedPair E F e ∈ S)
    (n : ℕ) : rowAverage E F n ∈ S := by
  apply S.smul_mem
  apply S.sum_mem
  intro k _
  have hk : ⊥ < IntrinsicGeometry.chain (I := I) (k + 1) :=
    IntrinsicGeometry.chain_strictMono (Nat.zero_lt_succ k)
  exact recovers_sum f S E F himage (firstRowCell hk)
    ((firstRow_mem_image_iff f _ hk).mpr (chain_mem_recoveredIndices f (k + 1)))

theorem rowAverage_error (hF : Orthonormal ℝ F) {n : ℕ} (hn : 0 < n) :
    ‖rowAverage E F n - E ⊥‖ = 1 / Real.sqrt (n : ℝ) := by
  let v (k : ℕ) := F (IntrinsicGeometry.chain (k + 1))
  have hv : Orthonormal ℝ v :=
    hF.comp _ (IntrinsicGeometry.chain_strictMono.injective.comp Nat.succ_injective)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdiff : rowAverage E F n - E ⊥ = (1 / (n : ℝ)) • ∑ k ∈ Finset.range n, v k := by
    simp only [rowAverage, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, one_div_mul_cancel hn', one_smul,
      add_sub_cancel_left, v]
  have hnorm : ‖∑ k ∈ Finset.range n, v k‖ = Real.sqrt (n : ℝ) := by
    rw [norm_eq_sqrt_real_inner]
    congr 1
    simpa using hv.inner_sum (fun _ => 1) (fun _ => 1) (Finset.range n)
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm]
  have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  field_simp
  nlinarith

theorem firstRowVector_mem (hS : IsClosed (S : Set H)) (hF : Orthonormal ℝ F)
    (himage : ∀ e : Cell I, e ∈ Set.range f → signedPair E F e ∈ S) :
    E ⊥ ∈ S := by
  apply hS.mem_of_tendsto (f := fun n : ℕ => rowAverage E F (n + 1))
    (b := atTop) ?_ (.of_forall fun n => rowAverage_mem f S E F himage (n + 1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.sqrt_zero] at h
  convert h using 1
  funext n
  rw [rowAverage_error E F hF (Nat.zero_lt_succ n)]
  simp [Nat.cast_add]

theorem columnVector_mem (hS : IsClosed (S : Set H)) (hF : Orthonormal ℝ F)
    (himage : ∀ e : Cell I, e ∈ Set.range f → signedPair E F e ∈ S)
    {j : I} (hj : j ∈ recoveredIndices f) (hpos : ⊥ < j) : F j ∈ S := by
  have h := recovers_sum f S E F himage (firstRowCell hpos)
    ((firstRow_mem_image_iff f _ hpos).mpr hj)
  have hs := S.sub_mem h (firstRowVector_mem f S E F hS hF himage)
  simpa [firstRowCell] using hs

theorem recoveredIndices_countable [TopologicalSpace.SeparableSpace S]
    (hS : IsClosed (S : Set H)) (hF : Orthonormal ℝ F)
    (himage : ∀ e : Cell I, e ∈ Set.range f → signedPair E F e ∈ S) :
    (recoveredIndices f).Countable := by
  let J := {j : I | j ∈ recoveredIndices f ∧ ⊥ < j}
  let v (j : J) : S := ⟨F j, columnVector_mem f S E F hS hF himage j.property.1 j.property.2⟩
  have hd : Pairwise (fun i j : J => Disjoint (Metric.ball (v i) (1 / 2))
      (Metric.ball (v j) (1 / 2))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hinner : ⟪F i.val, F j.val⟫ = 0 :=
      (orthonormal_iff_ite.mp hF i.val j.val).trans (if_neg (fun h => hij (Subtype.ext h)))
    have hdist : 1 ≤ dist (v i) (v j) := by
      change 1 ≤ dist (F i.val) (F j.val)
      rw [dist_eq_norm]
      have hsq := norm_sub_sq_real (F i.val) (F j.val)
      rw [hinner, hF.norm_eq_one i.val, hF.norm_eq_one j.val] at hsq
      nlinarith [norm_nonneg (F i.val - F j.val)]
    have hxi' := Metric.mem_ball.mp hxi
    have hxj' := Metric.mem_ball.mp hxj
    have ht := dist_triangle_left (v i) (v j) x
    linarith
  have hc : Countable J := Pairwise.countable_of_isOpen_disjoint hd
    (fun _ => Metric.isOpen_ball) (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  have hJ : J.Countable := Set.countable_coe_iff.mp hc
  apply hJ.insert (⊥ : I) |>.mono
  intro j hj
  by_cases he : j = ⊥
  · exact Or.inl he
  · exact Or.inr ⟨hj, bot_lt_iff_ne_bot.mpr he⟩

variable [PredOrder I]

omit [PredOrder I] in
theorem rowVector_mem (hS : IsClosed (S : Set H)) (hF : Orthonormal ℝ F)
    (himage : ∀ e : Cell I, e ∈ Set.range f → signedPair E F e ∈ S)
    {i : I} (hi : i ∈ recoveredIndices f) : E i ∈ S := by
  let e : Cell I := ⟨i, Order.succ i, Order.lt_succ i⟩
  have hj := succ_mem_recoveredIndices f hi
  have hs := recovers_sum f S E F himage e (cell_mem_of_indices_mem f e hi hj)
  have hf := columnVector_mem f S E F hS hF himage hj (bot_lt_of_lt e.row_lt_col)
  simpa [e] using S.sub_mem hs hf

theorem signed_image_eq (D : Set H)
    (hD : ∀ x, x ∈ D ↔ ∃ e : Cell I, e ∈ Set.range f ∧
      (x = signedPair E F e ∨ x = -signedPair E F e))
    : D = signedPairsOver E F (recoveredIndices f) := by
  ext x
  simp only [hD, signedPairsOver, Set.mem_setOf_eq, cell_mem_image_iff, and_assoc]

end Vectors
end
end YTheoryNIP.StepOne
