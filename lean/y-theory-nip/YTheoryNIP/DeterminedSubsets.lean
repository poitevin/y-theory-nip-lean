import YTheoryNIP.NIPPatterns
import YTheoryNIP.NIPCoordinateData
import YTheoryNIP.RelativeGapCode
import YTheoryNIP.HilbertEvaluationCover

/-! Polynomially many subsets are determined by a finite row family
between fixed thresholds, for every formula of the pure Banach-ball language. -/

namespace YTheoryNIP.DeterminedSubsets

open NormFormula.HalfGraph FormulaApproximation NIPCoordinateData NIPPatterns
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal RealInnerProductSpace

noncomputable section

set_option maxHeartbeats 750000

private theorem small_diff {x y η : ℝ} (hx : |x| < η) (hy : |y| < η) :
    |x-y| < 2*η := by
  have h : |x-y| ≤ |x|+|y| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 y
  linarith

variable {m k n : ℕ} {Γ : Context language (m+k)}

private abbrev RowY (Γ : Context language (m+k)) := Row concreteY Γ
private abbrev ParamY (Γ : Context language (m+k)) := Parameter concreteY Γ

private theorem approximate_of_codes
    (φ : Formula language Γ) {ε δ : ℝ} (hδ : 0 < δ) (L : ℕ)
    (approx : ∀ {S T : Finset ℕ} (f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ))
      (x y : concreteY.Assignment Γ), Data δ L f x y →
        |(φ.realize concreteY x : ℝ) - (φ.realize concreteY y : ℝ)| < ε)
    (a : RowY Γ) (b b' : ParamY Γ)
    (B : Finset ℕ) {K : ℕ} (t t' : Fin K → ℕ)
    (horder : RelativeGapCode.code B L t = RelativeGapCode.code B L t')
    (houta : ∀ i side j, j ∉ B → |coordinate side (a i).val j| < δ/4)
    (houtb : ∀ i side j, j ∉ RelativeGapCode.support t → |coordinate side (b i).val j| < δ/4)
    (houtb' : ∀ i side j, j ∉ RelativeGapCode.support t' → |coordinate side (b' i).val j| < δ/4)
    (hcoeff : ∀ i side j,
      |coordinate side (b i).val (t j)-coordinate side (b' i).val (t' j)| ≤ δ/4)
    (hgram : ∀ i j, |⟪(b i).val.toHilbert,(b j).val.toHilbert⟫ -
        ⟪(b' i).val.toHilbert,(b' j).val.toHilbert⟫| ≤ δ/4)
    (hmixed : ∀ i j, |⟪(b i).val.toHilbert,(a j).val.toHilbert⟫ -
        ⟪(b' i).val.toHilbert,(a j).val.toHilbert⟫| ≤ δ/4) :
    |value concreteY φ a b - value concreteY φ a b'| < ε := by
  obtain ⟨f,hgap,hbase,hlabel⟩ := RelativeGapCode.exists_match horder
  have base_inv (w : ↥(↑(B ∪ RelativeGapCode.support t) : Set ℕ)) (hw : (f w).val ∈ B) :
      w.val ∈ B := by
    let z : ↥(↑(B ∪ RelativeGapCode.support t) : Set ℕ) :=
      ⟨(f w).val,Finset.mem_union_left _ hw⟩
    have he : f z = f w := Subtype.ext (hbase z hw)
    exact (f.injective he) ▸ hw
  have support_inv (w : ↥(↑(B ∪ RelativeGapCode.support t) : Set ℕ))
      (hw : (f w).val ∈ RelativeGapCode.support t') : w.val ∈ RelativeGapCode.support t := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
    let z : ↥(↑(B ∪ RelativeGapCode.support t) : Set ℕ) :=
      ⟨t j,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    have he : f z = f w := Subtype.ext ((hlabel z j rfl).trans hj)
    exact (f.injective he) ▸ (Finset.mem_image_of_mem t (Finset.mem_univ j))
  apply approx f (join a b) (join a b')
  refine ⟨?_,?_,hgap,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j side w hw => ?_) (fun j side w hw => ?_) i
    · rw [join_left]
      exact (houta j side w (fun h => hw (Finset.mem_union_left _ h))).trans (by linarith)
    · rw [join_right]
      exact (houtb j side w (fun h => hw (Finset.mem_union_right _ h))).trans (by linarith)
  · intro i
    refine Fin.addCases (fun j side w hw => ?_) (fun j side w hw => ?_) i
    · rw [join_left]
      exact (houta j side w (fun h => hw (Finset.mem_union_left _ h))).trans (by linarith)
    · rw [join_right]
      exact (houtb' j side w (fun h => hw (Finset.mem_union_right _ h))).trans (by linarith)
  · intro i
    refine Fin.addCases (fun j side w => ?_) (fun j side w => ?_) i
    · simp only [join_left]
      by_cases hw : w.val ∈ B
      · rw [hbase w hw,sub_self,abs_zero]
        exact hδ
      · exact (small_diff (houta j side _ hw)
          (houta j side _ (fun h => hw (base_inv w h)))).trans (by linarith)
    · simp only [join_right]
      by_cases hw : w.val ∈ RelativeGapCode.support t
      · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hw
        rw [hlabel w z hz.symm,← hz]
        exact (hcoeff j side z).trans_lt (by linarith)
      · exact (small_diff (houtb j side _ hw)
          (houtb' j side _ (fun h => hw (support_inv w h)))).trans (by linarith)
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [join_left,sub_self,abs_zero] using hδ
      · simp only [join_left,join_right]
        rw [real_inner_comm (b j).val.toHilbert (a i).val.toHilbert,
          real_inner_comm (b' j).val.toHilbert (a i).val.toHilbert]
        exact (hmixed j i).trans_lt (by linarith)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [join_right,join_left]
        exact (hmixed i j).trans_lt (by linarith)
      · simp only [join_right]
        exact (hgram i j).trans_lt (by linarith)

private abbrev ParameterCode (B : Finset ℕ) (L K k C G D : ℕ) (ι : Type) :=
  RelativeGapCode.Code B L K ×
    (Fin k → Bool → Fin K → Fin C) ×
    (Fin k → Fin k → Fin G) ×
    (Fin k → HilbertEvaluationCover.Code ι D)

private theorem card_parameterCode (B : Finset ℕ) (L K k C G D : ℕ) (ι : Type) [Fintype ι] :
    Fintype.card (ParameterCode B L K k C G D ι) =
      Fintype.card (RelativeGapCode.Code B L K) * (C^(K*2*k) * (G^(k*k) *
        (2*Fintype.card ι+1)^(D*k))) := by
  have hD : Fintype.card (Fin k → HilbertEvaluationCover.Code ι D) =
      (2*Fintype.card ι+1)^(D*k) := by
    rw [Fintype.card_fun,HilbertEvaluationCover.card_code]
    simp only [Fintype.card_fin,← pow_mul]
  have htail : Fintype.card ((Fin k → Bool → Fin K → Fin C) ×
      (Fin k → Fin k → Fin G) × (Fin k → HilbertEvaluationCover.Code ι D)) =
      C^(K*2*k) * (G^(k*k) * (2*Fintype.card ι+1)^(D*k)) := by
    rw [Fintype.card_prod,Fintype.card_prod,hD]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  exact (Fintype.card_prod _ _).trans (congrArg (fun t => Fintype.card (RelativeGapCode.Code B L K) * t) htail)

/-- Proposition on determined subsets. The constants depend only on the
formula, its indicated sorts, and the two thresholds. Both tuple lengths
are allowed to be zero. -/
theorem determined_subsets_polynomial (φ : Formula language Γ) {r s : ℝ} (hrs : r < s) :
    ∃ C A : ℕ, ∀ n (rows : Fin n → RowY Γ),
      (determined (fun i b => value concreteY φ (rows i) b) r s).card ≤ C*(n+1)^A := by
  classical
  obtain ⟨δ,L,hδ,_,approx⟩ := uniform_formula_approximation φ (ε := (s-r)/4) (by linarith)
  let η := δ/4
  have hη : 0 < η := by dsimp [η]; positivity
  let radius (i : Fin (m+k)) : ℚ≥0 := Γ i
  let R : ℝ := 1 + (Finset.univ.sup radius : ℚ≥0)
  have hR : 0 < R := by unfold R; positivity
  have bound (j : Fin (m+k)) (x : RationalNormBall Y (Γ j)) : ‖x.val.toHilbert‖ ≤ R := by
    have hsup : radius j ≤ Finset.univ.sup radius := Finset.le_sup (Finset.mem_univ j)
    have hc : (radius j : ℝ) ≤ (Finset.univ.sup radius : ℚ≥0) := by exact_mod_cast hsup
    exact (Y.hilbert_norm_le_norm _).trans (x.property.trans (hc.trans (by dsimp [R]; linarith)))
  let J := ⌊R^2 / η^2⌋₊
  let K := k*J
  let C₁ := meshSize R η
  let C₂ := meshSize (R^2) η
  have hu : ∀ (n : ℕ) (rows : Fin n → RowY Γ) (j : Fin n × Fin m),
      ‖(rows j.1 j.2).val.toHilbert‖ ≤ R :=
    fun _ rows j => bound _ (rows j.1 j.2)
  -- The same length bound works for every finite family of Hilbert test vectors.
  let D := HilbertEvaluationCover.correctionCount R η
  have hcover (ι : Type) (u : ι → HilbertSpace) (h : ∀ i, ‖u i‖ ≤ R) :
      ∃ code : {v : HilbertSpace // ‖v‖ ≤ R} → HilbertEvaluationCover.Code ι D,
        ∀ v w, code v = code w → ∀ i, |⟪v.val,u i⟫ - ⟪w.val,u i⟫| ≤ η := by
    exact HilbertEvaluationCover.hilbert_code R η hR hη u h
  let C₀ := orderTypeConstant K * (L+1)^(K*K) * (4*L+7)^K
  refine ⟨C₀ * (m*J+1)^K * (C₁^(K*2*k) * (C₂^(k*k) * (2*m+1)^(D*k))), K+D*k,
    fun n rows => ?_⟩
  let B := rowIndexSet (fun i => largeTuple η hη (rows i))
  have hB : B.card ≤ n * (m*J) := by
    simpa only [Fintype.card_fin] using card_rowIndexSet_le
      (fun i => largeTuple η hη (rows i)) (m*J)
      (fun i => card_largeTuple_le hη (rows i) (fun j => bound _ (rows i j)))
  let test (i : Fin n × Fin m) := (rows i.1 i.2).val.toHilbert
  obtain ⟨mixed,hmixed⟩ := hcover (Fin n × Fin m) test (hu n rows)
  let indices (b : ParamY Γ) : Fin K → ℕ := padding (largeTuple η hη b)
  have hsup (b : ParamY Γ) : largeTuple η hη b ⊆ RelativeGapCode.support (indices b) :=
    mem_image_padding (card_largeTuple_le hη b (fun i => bound _ (b i)))
  let code (b : ParamY Γ) : ParameterCode B L K k C₁ C₂ D (Fin n × Fin m) :=
    ⟨RelativeGapCode.code B L (indices b),
      fun i side j => mesh R η hη (coordinate side (b i).val (indices b j)),
      fun i j => mesh (R^2) η hη ⟪(b i).val.toHilbert,(b j).val.toHilbert⟫,
      fun i => mixed ⟨(b i).val.toHilbert,bound _ (b i)⟩⟩
  have hcode (b b' : ParamY Γ) (h : code b = code b') (i : Fin n) :
      |value concreteY φ (rows i) b - value concreteY φ (rows i) b'| < s-r := by
    refine (approximate_of_codes φ hδ L approx (rows i) b b' B (indices b) (indices b')
      (congrArg Prod.fst h) ?_ ?_ ?_ ?_ ?_ ?_).trans (by linarith)
    · intro j side x hx
      exact abs_coordinate_lt_outside_tuple hη (rows i) j side
        (fun hx' => hx (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx'⟩))
    · intro j side x hx
      exact abs_coordinate_lt_outside_tuple hη b j side (fun hx' => hx (hsup b hx'))
    · intro j side x hx
      exact abs_coordinate_lt_outside_tuple hη b' j side (fun hx' => hx (hsup b' hx'))
    · intro j side x
      have he := congrFun (congrFun (congrFun (congrArg (fun z => z.2.1) h) j) side) x
      exact (mesh_close hη ((abs_coordinate_le _ _ _).trans (bound _ (b j)))
        ((abs_coordinate_le _ _ _).trans (bound _ (b' j))) he).le
    · intro j l
      have hterm (c : ParamY Γ) :
          |⟪(c j).val.toHilbert,(c l).val.toHilbert⟫| ≤ R^2 := by
        rw [pow_two]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (bound _ (c j)) (bound _ (c l)) (norm_nonneg _) hR.le)
      have he := congrFun (congrFun (congrArg (fun z => z.2.2.1) h) j) l
      exact (mesh_close hη (hterm b) (hterm b') he).le
    · intro j l
      exact hmixed ⟨_,bound _ (b j)⟩ ⟨_,bound _ (b' j)⟩
        (congrFun (congrArg (fun z => z.2.2.2) h) j) (i,l)
  apply (card_determined_le_of_code _ code hcode).trans
  have hι : Fintype.card (Fin n × Fin m) = n*m := by simp
  rw [card_parameterCode, hι]
  have hB' : B.card+1 ≤ (m*J+1)*(n+1) := by nlinarith
  have htests : 2*(n*m)+1 ≤ (2*m+1)*(n+1) := by nlinarith
  calc
    _ ≤ (C₀ * ((m*J+1)*(n+1))^K) *
        (C₁^(K*2*k) * (C₂^(k*k) * (((2*m+1)*(n+1)))^(D*k))) := by
      gcongr
      · exact (RelativeGapCode.card_code_le B L K).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB' _))
    _ = _ := by simp only [mul_pow, pow_add]; ring

end
end YTheoryNIP.DeterminedSubsets
