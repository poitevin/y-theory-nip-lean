import YTheoryNIP.NormTypeSequences

/-! Explicit representation of bounded norm types by Hilbert and coordinate limits. -/

namespace YTheoryNIP.BoundedNormTypes

open Filter Set Topology OmittedColumn WeakPairLimit
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {I : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [Countable I]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

omit [NoMaxOrder I] [Countable I] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] in
private theorem hilbert_le_augmented (x : BanachSum I K) : ‖x.val‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OmittedColumn.norm_sq]
  linarith [sq_nonneg (OmittedColumn.q I x.val.fst)]

omit [NoMaxOrder I] [Countable I] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] in
private theorem ball_hilbert_le (x : Ball (BanachSum I K)) : ‖x.val.val‖ ≤ 1 :=
  (hilbert_le_augmented x.val).trans (by simpa using x.property)

omit [NoMaxOrder I] [Countable I] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] in
private theorem weaklyNull_fst {z : ℕ → HilbertSum I K} (hz : WeaklyNull z) :
    WeaklyNull (fun n => (z n).fst) := by
  intro v
  simpa only [WithLp.prod_inner_apply, inner_zero_right, add_zero] using
    hz (WithLp.toLp 2 (v, (0 : K)))

private theorem exists_norm_subsequence {H : Type*} [NormedAddCommGroup H]
    (z : ℕ → H) {C : ℝ} (hz : ∀ n, ‖z n‖ ≤ C) :
    ∃ (r : ℝ) (φ : ℕ → ℕ), 0 ≤ r ∧ StrictMono φ ∧
      Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 r) := by
  obtain ⟨r,hr,φ,hφ,ht⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := C)).tendsto_subseq
    (fun n => ⟨norm_nonneg (z n),hz n⟩)
  exact ⟨r,φ,hr.1,hφ,ht⟩

/-- Data of the manuscript's representation. For each of the four functions
the upper extreme is stored at true and the negative lower extreme at false. -/
structure Representation (p : Ball (BanachSum I K) → ℝ) where
  y : BanachSum I K
  r₀ : ℝ
  κ : ℝ
  b : I → Bool → ℝ
  a : InfiniteColumns I → Bool → ℝ
  r₀_nonneg : 0 ≤ r₀
  κ_nonneg : 0 ≤ κ
  hilbert_bound : ‖y.val‖ ^ 2 + r₀ ^ 2 ≤ 1
  κ_bound : κ ≤ Real.sqrt 2 * r₀
  b_bounds : ∀ i sign, 0 ≤ b i sign ∧ b i sign ≤ r₀
  a_bounds : ∀ j sign, 0 ≤ a j sign ∧ a j sign ≤ r₀
  b_antitone : ∀ sign, Antitone (fun i => b i sign)
  a_monotone : ∀ sign, Monotone (fun j => a j sign)
  profile_eq (x : Ball (BanachSum I K)) :
    p x = Real.sqrt (‖x.val.val + y.val‖ ^ 2 + r₀ ^ 2 +
      profileQ κ b a (x.val.val.fst + y.val.fst) ^ 2)

/-- Every bounded norm type has the explicit monotone-function
representation of the manuscript. -/
theorem exists_representation {p : Ball (BanachSum I K) → ℝ}
    (hp : p ∈ pointwiseTypes (BanachSum I K)) : Nonempty (Representation p) := by
  letI := Classification.Presentation.l2_separable I
  letI := Classification.Presentation.l2_separable (Columns I)
  letI := Classification.Presentation.withLp_separable
    (HilbertCoordinates.L2 I) (HilbertCoordinates.L2 (Columns I))
  letI := Classification.Presentation.withLp_separable (Space I) K
  let g := hilbertEquiv I K
  letI : TopologicalSpace.SeparableSpace (BanachSum I K) :=
    g.symm.surjective.denseRange.separableSpace g.symm.continuous
  obtain ⟨v,hv⟩ := exists_profile_sequence hp
  let u (n : ℕ) : HilbertSum I K := (v n).val.val
  obtain ⟨y,φ,hφ,hy⟩ := exists_weaklyNull_subsequence u (fun n => ball_hilbert_le (v n))
  let d (n : ℕ) := u (φ n) - y
  obtain ⟨r,ψ,hr,hψ,hd⟩ := exists_norm_subsequence d (fun n =>
    (norm_sub_le _ _).trans (add_le_add_left (ball_hilbert_le (v (φ n))) _))
  let w (n : ℕ) := d (ψ n)
  have hw : WeaklyNull w := fun a => (hy a).comp hψ.tendsto_atTop
  let z (n : ℕ) := (w n).fst
  have hz : WeaklyNull z := weaklyNull_fst hw
  obtain ⟨L,hQ⟩ := exists_translated_limits hz
  have hnorm : Tendsto (fun n => ‖w (L.subseq n)‖) atTop (𝓝 r) :=
    hd.comp L.strictMono.tendsto_atTop
  obtain ⟨hκ,hκb,hbb,hab⟩ := L.bounds_of_norm_limit hnorm (fun n => WithLp.norm_fst_le _ _)
  let seq (n : ℕ) := φ (ψ (L.subseq n))
  have hseq : Tendsto seq atTop atTop :=
    hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp L.strictMono.tendsto_atTop)
  have hreconstruct (x : HilbertSum I K) (n : ℕ) :
      x + u (seq n) = (x + y) + w (L.subseq n) := by
    dsimp [seq,w,d]
    abel
  have hHilbert (x : HilbertSum I K) :
      Tendsto (fun n => ‖x + u (seq n)‖ ^ 2) atTop (𝓝 (‖x + y‖ ^ 2 + r^2)) := by
    have hInner := (hw (x+y)).comp L.strictMono.tendsto_atTop
    have hC : Tendsto (fun _ : ℕ => ‖x+y‖^2) atTop (𝓝 (‖x+y‖^2)) := tendsto_const_nhds
    have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have h' : Tendsto (fun n => (‖x+y‖ ^ 2 + 2 * ⟪w (L.subseq n),x+y⟫) +
        ‖w (L.subseq n)‖^2) atTop (𝓝 (‖x+y‖ ^ 2 + r^2)) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        (hC.add (hTwo.mul hInner)).add (hnorm.pow 2)
    refine h'.congr fun n => ?_
    change ‖x+y‖^2 + 2 * ⟪w (L.subseq n),x+y⟫ + ‖w (L.subseq n)‖^2 =
      ‖x + u (seq n)‖^2
    rw [hreconstruct, norm_add_sq_real (x+y) (w (L.subseq n)),
      real_inner_comm (x+y)]
  have hvalue (x : Ball (BanachSum I K)) :
      p x ^ 2 = ‖x.val.val + y‖ ^ 2 + r ^ 2 +
        profileQ L.κ L.b L.a (x.val.val.fst + y.fst) ^ 2 := by
    have hpoint := ((tendsto_pi_nhds.mp hv x).comp hseq).pow 2
    have hq := hQ (x.val.val.fst + y.fst)
    have hsum := (hHilbert x.val.val).add (hq.pow 2)
    apply tendsto_nhds_unique hpoint
    refine hsum.congr fun n => ?_
    change ‖x.val.val + u (seq n)‖^2 +
      OmittedColumn.q I ((x.val.val.fst + y.fst) + z (L.subseq n))^2 =
      ‖x.val + (v (seq n)).val‖^2
    rw [OmittedColumn.norm_sq]
    change ‖x.val.val + u (seq n)‖^2 + _ =
      ‖x.val.val + u (seq n)‖^2 + OmittedColumn.q I (x.val.val + u (seq n)).fst^2
    congr 1
    rw [hreconstruct]
    rfl
  have henergy : ‖y‖ ^ 2 + r ^ 2 ≤ 1 := by
    have hh := hHilbert 0
    simp only [zero_add] at hh
    apply le_of_tendsto' hh
    intro n
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (ball_hilbert_le (v (seq n)))
  refine ⟨{
    y := ⟨y⟩
    r₀ := r
    κ := L.κ
    b := L.b
    a := L.a
    r₀_nonneg := hr
    κ_nonneg := hκ
    hilbert_bound := henergy
    κ_bound := hκb
    b_bounds := fun i sign => ⟨(L.b_bounds hz i sign).1,hbb i sign⟩
    a_bounds := fun j sign => ⟨(L.a_bounds hz j sign).1,hab j sign⟩
    b_antitone := L.b_antitone
    a_monotone := L.a_monotone
    profile_eq := fun x => ?_ }⟩
  change p x = Real.sqrt (‖x.val.val + y‖ ^ 2 + r ^ 2 +
    profileQ L.κ L.b L.a (x.val.val.fst + y.fst) ^ 2)
  rw [← hvalue x, Real.sqrt_sq ((pointwiseTypes_range hp x).1)]

end
end YTheoryNIP.BoundedNormTypes
