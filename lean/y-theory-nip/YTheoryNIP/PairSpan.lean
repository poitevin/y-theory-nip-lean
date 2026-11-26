import YTheoryNIP.StepFour

/-! The normalized positive pairs span the omitted-column coordinate space densely. -/

namespace YTheoryNIP.EmbeddingNormalForm

open NormFormula HilbertCoordinates OmittedColumn CellGraph Filter
open scoped Topology RealInnerProductSpace

noncomputable section

variable {I : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]

def pairVector (e : Cell I) : Space I :=
  (Real.sqrt 2)⁻¹ • (row e.row + col (pairIndices I e).2)

theorem pairVector_dense : Dense
    (Submodule.span ℝ (Set.range (pairVector (I := I))) : Set (Space I)) := by
  let S := (Submodule.span ℝ (Set.range (pairVector (I := I)))).topologicalClosure
  have hclosed : IsClosed (S : Set (Space I)) := Submodule.isClosed_topologicalClosure _
  have hpair (e : Cell I) : row e.row + col (pairIndices I e).2 ∈ S := by
    have hp : pairVector e ∈ S := Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self e))
    have h := S.smul_mem (Real.sqrt 2) hp
    simpa only [pairVector, smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul] using h
  let j (n : ℕ) : Columns I := ⟨IntrinsicGeometry.chain (n+1),
    IntrinsicGeometry.chain_strictMono (Nat.zero_lt_succ n)⟩
  let v (n : ℕ) : Space I := col (j n)
  have hv : Orthonormal ℝ v := (coordinates_orthonormal I (Columns I)).comp
    (fun n => Sum.inr (j n)) (fun n m h => Nat.succ_injective
      (IntrinsicGeometry.chain_strictMono.injective (congrArg Subtype.val (Sum.inr.inj h))))
  let avg (n : ℕ) : Space I := (1 / (n : ℝ)) • ∑ k ∈ Finset.range n, (row (⊥ : I) + v k)
  have hmem (n : ℕ) : avg n ∈ S := by
    apply S.smul_mem
    exact S.sum_mem (fun k _ => hpair (firstRowCell (j k).property))
  have herr {n : ℕ} (hn : 0 < n) : ‖avg n - row (⊥ : I)‖ = 1 / Real.sqrt (n : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hdiff : avg n - row (⊥ : I) = (1 / (n : ℝ)) • ∑ k ∈ Finset.range n, v k := by
      simp only [avg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, one_div_mul_cancel hn', one_smul,
        add_sub_cancel_left]
    have hnorm : ‖∑ k ∈ Finset.range n, v k‖ = Real.sqrt (n : ℝ) := by
      rw [norm_eq_sqrt_real_inner]
      congr 1
      simpa using hv.inner_sum (fun _ => 1) (fun _ => 1) (Finset.range n)
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm]
    have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    field_simp
    nlinarith
  have hrow : row (⊥ : I) ∈ S := by
    apply hclosed.mem_of_tendsto (f := fun n : ℕ => avg (n+1))
      (b := atTop) ?_ (.of_forall fun n => hmem (n+1))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.sqrt_zero] at h
    convert h using 1
    funext n
    rw [herr (Nat.zero_lt_succ n)]
    simp [Nat.cast_add]
  have hcol (j : Columns I) : col j ∈ S := by
    have h : row (⊥ : I) + col j - row (⊥ : I) ∈ S :=
      S.sub_mem (hpair (firstRowCell j.property)) hrow
    rwa [add_sub_cancel_left] at h
  have hall (i : I) : row i ∈ S := by
    obtain ⟨j, hij⟩ := exists_gt i
    let c : Columns I := ⟨j,bot_lt_of_lt hij⟩
    have h : row i + col c - col c ∈ S := S.sub_mem (hpair ⟨i,j,hij⟩) (hcol c)
    rwa [add_sub_cancel_right] at h
  have hl : Submodule.span ℝ (Set.range (Sum.elim (row : I → Space I) col)) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; cases i with | inl i => exact hall i | inr j => exact hcol j)
  have h := Submodule.topologicalClosure_mono hl
  rw [span_coordinates I (Columns I), hclosed.submodule_topologicalClosure_eq] at h
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (top_le_iff.mp h)

end
end YTheoryNIP.EmbeddingNormalForm
