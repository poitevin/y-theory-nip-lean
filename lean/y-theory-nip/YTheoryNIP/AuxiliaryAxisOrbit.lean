import YTheoryNIP.AuxiliaryIsomorphism
import YTheoryNIP.GramIsometry
import YTheoryNIP.HilbertAbsorption

/-! The Hilbert-space part of the orbit argument for a supplied order relabeling. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples HilbertCoordinates Filter
open scoped RealInnerProductSpace NNReal Topology

noncomputable section

universe u

variable {I H : Type u} [LinearOrder I] [Nonempty I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def axisFamily (A : Axes I H) : I ⊕ I → H :=
  Sum.elim (fun i => (A.E i).val) (fun i => (A.F i).val)

private def axisSpan (A : Axes I H) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range (axisFamily A))).topologicalClosure

omit [LinearOrder I] [Nonempty I] in
private theorem axisSpan_complete (A : Axes I H) : CompleteSpace (axisSpan A) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private def axis (A : Axes I H) (i : I ⊕ I) : axisSpan A :=
  ⟨axisFamily A i, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem axisOrthogonal (A : Axes I H) :
    (Submodule.span ℝ (Set.range (axis A)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hvan (i : I ⊕ I) : ⟪x.val,axisFamily A i⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  have horth : x.val ∈ (axisSpan A)ᗮ := by
    unfold axisSpan
    rw [Submodule.orthogonal_closure]
    have hs : Submodule.span ℝ (Set.range (axisFamily A)) ≤ (ℝ ∙ x.val)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hvan i)
    exact (Submodule.mem_orthogonal' _ _).mpr fun y hy =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hy)
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp horth _ x.property)

private def axisBasis (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A)) :
    HilbertBasis (I ⊕ I) ℝ (axisSpan A) :=
  @HilbertBasis.mkOfOrthogonalEqBot _ _ _ (axisSpan A) _ _ (axisSpan_complete A)
    (axis A) hA (axisOrthogonal A)

omit [LinearOrder I] [Nonempty I] in
private theorem axisBasis_apply (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    (i : I ⊕ I) : axisBasis A hA i = axis A i :=
  congrFun (@HilbertBasis.coe_mkOfOrthogonalEqBot _ _ _ (axisSpan A) _ _ (axisSpan_complete A)
    (axis A) hA (axisOrthogonal A)) i

private def split (A : Axes I H) :
    H ≃ₗᵢ[ℝ] WithLp 2 (axisSpan A × (axisSpan A)ᗮ) :=
  letI := axisSpan_complete A
  (axisSpan A).orthogonalDecomposition

omit [LinearOrder I] [Nonempty I] in
private theorem split_basis_repr (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    (x : H) (i : I ⊕ I) :
    (axisBasis A hA).repr (split A x).fst i = ⟪axisFamily A i,x⟫ := by
  letI := axisSpan_complete A
  rw [HilbertBasis.repr_apply_apply,axisBasis_apply]
  change ⟪axis A i, ((axisSpan A).orthogonalDecomposition x).fst⟫ = _
  rw [Submodule.fst_orthogonalDecomposition_apply,Submodule.inner_orthogonalProjection_eq_of_mem_left]
  rfl

omit [Nonempty I] in
/-- A permutation of the index labels that matches every named coefficient can be
extended on the invisible Hilbert summand using equality of the full Gram
matrices. This establishes the geometric implication in the orbit proof. -/
theorem exists_hilbert_permutation (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    (σ : I ≃ I) {n : ℕ} (a b : Fin n → H)
    (hcoeff : ∀ r i, ⟪axisFamily A i,a r⟫ =
      ⟪axisFamily A ((Equiv.sumCongr σ σ) i),b r⟫)
    (hgram : ∀ r s, ⟪a r,a s⟫ = ⟪b r,b s⟫) :
    ∃ W : H ≃ₗᵢ[ℝ] H, (∀ r, W (a r) = b r) ∧
      (∀ i, W (A.E i).val = (A.E (σ i)).val) ∧
      (∀ i, W (A.F i).val = (A.F (σ i)).val) := by
  classical
  let e := Equiv.sumCongr σ σ
  let B := axisBasis A hA
  let L := B.repr.trans ((reindexL2 e).trans B.repr.symm)
  have hrepr (x : axisSpan A) (i : I ⊕ I) : B.repr (L x) (e i) = B.repr x i := by
    change B.repr (B.repr.symm (reindexL2 e (B.repr x))) (e i) = _
    rw [LinearIsometryEquiv.apply_symm_apply,reindexL2_apply]
  have hfst (r : Fin n) : L (split A (a r)).fst = (split A (b r)).fst := by
    apply B.repr.injective
    apply lp.ext
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hrepr]
    exact (split_basis_repr A hA (a r) j).trans
      ((hcoeff r j).trans (split_basis_repr A hA (b r) (e j)).symm)
  have hsnd (r s : Fin n) :
      ⟪(split A (a r)).snd,(split A (a s)).snd⟫ =
        ⟪(split A (b r)).snd,(split A (b s)).snd⟫ := by
    have h₁ := ((split A).inner_map_map (a r) (a s)).trans
      ((hgram r s).trans ((split A).inner_map_map (b r) (b s)).symm)
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply] at h₁
    change ⟪(split A (a r)).fst,(split A (a s)).fst⟫ +
      ⟪(split A (a r)).snd,(split A (a s)).snd⟫ =
      ⟪(split A (b r)).fst,(split A (b s)).fst⟫ +
      ⟪(split A (b r)).snd,(split A (b s)).snd⟫ at h₁
    have h₂ : ⟪(split A (a r)).fst,(split A (a s)).fst⟫ =
        ⟪(split A (b r)).fst,(split A (b s)).fst⟫ := by
      rw [← hfst r,← hfst s,L.inner_map_map]
    linarith
  obtain ⟨D,hD⟩ := exists_linearIsometryEquiv_of_gram_eq
    (fun r => (split A (a r)).snd) (fun r => (split A (b r)).snd) hsnd
  let W := (split A).trans ((L.withLpProdCongr 2 D).trans (split A).symm)
  have W_eq (x y : H) (hf : L (split A x).fst = (split A y).fst)
      (hs : D (split A x).snd = (split A y).snd) : W x = y := by
    apply (split A).injective
    change split A ((split A).symm ((L.withLpProdCongr 2 D) (split A x))) = split A y
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact WithLp.ofLp_injective 2 (Prod.ext hf hs)
  refine ⟨W,fun r => W_eq _ _ (hfst r) (hD r),?_⟩
  letI := axisSpan_complete A
  have hsplit (i : I ⊕ I) : split A (axisFamily A i) = WithLp.toLp 2 (axis A i,0) := by
    apply (split A).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    change _ = (axisSpan A).orthogonalDecomposition.symm _
    rw [Submodule.orthogonalDecomposition_symm_apply]
    change axisFamily A i = (axis A i).val + ((0 : (axisSpan A)ᗮ) : H)
    rw [Submodule.coe_zero,add_zero]
    rfl
  have haxis (i : I ⊕ I) : W (axisFamily A i) = axisFamily A (e i) := by
    apply W_eq
    · rw [hsplit,hsplit]
      change L (axis A i) = axis A (e i)
      apply B.repr.injective
      apply lp.ext
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      rw [hrepr,← axisBasis_apply A hA i,← axisBasis_apply A hA (e i)]
      change B.repr (B i) k = B.repr (B (e i)) (e k)
      rw [B.repr_self,B.repr_self,lp.single_apply,lp.single_apply]
      simp only [Pi.single_apply,e.injective.eq_iff]
    · rw [hsplit,hsplit]
      exact D.map_zero
  exact ⟨fun i => haxis (.inl i),fun i => haxis (.inr i)⟩

omit [Nonempty I] in
/-- Specialize the Hilbert relabeling to an order automorphism. -/
theorem exists_hilbert_relabel (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    (σ : I ≃o I) {n : ℕ} (a b : Fin n → H)
    (hcoeff : ∀ r i, ⟪axisFamily A i,a r⟫ =
      ⟪axisFamily A ((Equiv.sumCongr σ.toEquiv σ.toEquiv) i),b r⟫)
    (hgram : ∀ r s, ⟪a r,a s⟫ = ⟪b r,b s⟫) :
    ∃ W : H ≃ₗᵢ[ℝ] H, (∀ r, W (a r) = b r) ∧
      (∀ i, W (A.E i).val = (A.E (σ i)).val) ∧
      (∀ i, W (A.F i).val = (A.F (σ i)).val) :=
  exists_hilbert_permutation A hA σ.toEquiv a b hcoeff hgram

/-- With a global index relabeling supplied, the tuples have the same
complete auxiliary type. -/
theorem formula_eq_of_global_relabel (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    (σ : I ≃o I) {n : ℕ} (Γ : Fin n → ℚ≥0)
    (a b : (standard A).Assignment (HContext Γ))
    (hcoeff : ∀ r i, ⟪axisFamily A i,(a r : RationalNormBall H (Γ r)).val⟫ =
      ⟪axisFamily A ((Equiv.sumCongr σ.toEquiv σ.toEquiv) i),
        (b r : RationalNormBall H (Γ r)).val⟫)
    (hgram : ∀ r s, ⟪(a r : RationalNormBall H (Γ r)).val,(a s : RationalNormBall H (Γ s)).val⟫ =
      ⟪(b r : RationalNormBall H (Γ r)).val,(b s : RationalNormBall H (Γ s)).val⟫)
    (φ : Formula language (HContext Γ)) :
    φ.realize (standard A).toPrestructure a = φ.realize (standard A).toPrestructure b := by
  obtain ⟨W,hw,hE,hF⟩ := exists_hilbert_relabel A hA σ
    (fun r => (a r : RationalNormBall H (Γ r)).val)
    (fun r => (b r : RationalNormBall H (Γ r)).val) hcoeff hgram
  let f := structureIso A A σ W hE hF
  have h := Formula.realize_isomorphism f φ a
  have hb : f.toEmbedding.mapAssignment a = b := by
    funext r
    exact Subtype.ext (hw r)
  rw [hb] at h
  exact h

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
/-- Bessel's inequality makes every positive coefficient level finite,
even with an uncountable index set. -/
theorem finite_large_axis_coefficients (A : Axes I H)
    (hA : Orthonormal ℝ (axisFamily A)) (x : H) {ε : ℝ} (hε : 0 < ε) :
    {i : I ⊕ I | ε ≤ |⟪axisFamily A i,x⟫|}.Finite := by
  have hs : Summable (fun i => ⟪axisFamily A i,x⟫^2) := by
    simpa [Real.norm_eq_abs,sq_abs] using hA.inner_products_summable x
  have hf : {i : I ⊕ I | ε^2 ≤ ⟪axisFamily A i,x⟫^2}.Finite := by
    simpa using hs.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hε)
  refine hf.subset fun i hi => ?_
  change ε ≤ |⟪axisFamily A i,x⟫| at hi
  simpa [sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg _)).mpr hi

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
/-- A varying index with a nonzero ultralimit coefficient against a fixed
vector is eventually a single fixed index. This is the diagonal support
calculation in the orbit argument. -/
theorem eventually_constant_of_nonzero_axis_limit {Ω : Type*} (U : Ultrafilter Ω)
    (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A)) (x : H) (i : Ω → I ⊕ I)
    {c : ℝ} (ht : Tendsto (fun j => ⟪axisFamily A (i j),x⟫) U (𝓝 c)) (hc : c ≠ 0) :
    ∃ k, (∀ᶠ j in U, i j = k) ∧ ⟪axisFamily A k,x⟫ = c := by
  have hp : 0 < |c| / 2 := div_pos (abs_pos.mpr hc) (by norm_num)
  let s := {k : I ⊕ I | |c| / 2 ≤ |⟪axisFamily A k,x⟫|}
  have hs : s.Finite := finite_large_axis_coefficients A hA x hp
  have hm : ∀ᶠ j in U, ∃ k ∈ s, i j = k := by
    filter_upwards [ht.abs.eventually_const_lt (show |c| / 2 < |c| by linarith)] with j hj
    exact ⟨i j,hj.le,rfl⟩
  obtain ⟨k,_,hk⟩ := (Ultrafilter.eventually_exists_mem_iff hs).mp hm
  have hconst : Tendsto (fun j => ⟪axisFamily A (i j),x⟫) U (𝓝 (⟪axisFamily A k,x⟫)) :=
    tendsto_const_nhds.congr' (hk.mono fun j hj => by
      change ⟪axisFamily A k,x⟫ = ⟪axisFamily A (i j),x⟫
      rw [hj])
  exact ⟨k,hk,tendsto_nhds_unique hconst ht⟩

end
end YTheoryNIP.AuxiliaryLanguage
