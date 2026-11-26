import YTheoryNIP.StepTwoCoordinates

/-! The forward classification conditional on the supplied elementary embedding. -/

namespace YTheoryNIP.StepTwo

open ContinuousLogic IntrinsicFormula StepOne FirstOrder Filter
open NormFormula NormFormula.HalfGraph
open scoped FirstOrder RealInnerProductSpace

noncomputable section

variable {Ω M : Type} (U : Ultrafilter Ω) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] (f : ContinuousLogic.ElementaryEmbedding (banachModel M) (analyticPowerPre U))
    (hM : Theory.Models theoryY (banachModel M)) [TopologicalSpace.SeparableSpace M]

local notation "V" => BanachUltrapower U HilbertSpace
local notation "S" => sourceImage U f
local notation "A" => coordinateSpan U f hM
local notation "K" => complement U f hM
local notation "YJ" => CoordinateBanach U f hM

abbrev ClassifiedSpace := WithLp 2 (YJ × K)

theorem complement_separable : TopologicalSpace.SeparableSpace K := by
  let g (x : M) : S := ⟨hilbertEmbedding U f x, x, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩
  letI : TopologicalSpace.SeparableSpace S :=
    hg.denseRange.separableSpace ((hilbertEmbedding U f).continuous.subtype_mk _)
  let incl (k : K) : S := ⟨k.val, k.property.2⟩
  have hi : Isometry incl := Isometry.of_dist_eq fun _ _ => rfl
  exact hi.isEmbedding.separableSpace

private def fromSpan (a : A) : S :=
  ⟨a.val, coordinateSpan_le_image U f hM a.property⟩

private def fromComplement (k : K) : S := ⟨k.val, k.property.2⟩

private def merged (a : A) (k : K) : M :=
  fromImage U f (fromSpan U f hM a + fromComplement U f hM k)

private theorem hilbertEmbedding_merged (a : A) (k : K) :
    hilbertEmbedding U f (merged U f hM a k) = a.val + k.val :=
  hilbertEmbedding_fromImage U f _

private def assemble : ClassifiedSpace U f hM →ₗ[ℝ] M where
  toFun x := merged U f hM (coordinateIso U f hM x.fst.val) x.snd
  map_add' x y := by
    apply hilbertEmbedding_injective U f
    rw [map_add]
    simp only [hilbertEmbedding_merged, WithLp.add_fst, WithLp.add_snd,
      SeminormRenorm.val_add, map_add, Submodule.coe_add]
    abel
  map_smul' r x := by
    apply hilbertEmbedding_injective U f
    rw [map_smul]
    simp only [hilbertEmbedding_merged, WithLp.smul_fst, WithLp.smul_snd,
      SeminormRenorm.val_smul, map_smul, Submodule.coe_smul, smul_add, RingHom.id_apply]

private theorem assemble_norm (x : ClassifiedSpace U f hM) :
    ‖assemble U f hM x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖merged U f hM (coordinateIso U f hM x.fst.val) x.snd‖ ^ 2 =
    augmentedNorm (qJ U f hM) x.fst.val ^ 2 + ‖x.snd‖ ^ 2
  rw [merged, fromSpan, fromComplement, norm_split_sq U f hM, augmentedNorm_sq, (coordinateIso U f hM).norm_map,
    qJ_eq_intrinsic U f hM]

private theorem assemble_surjective : Function.Surjective (assemble U f hM) := by
  intro x
  let w : S := ⟨hilbertEmbedding U f x, x, rfl⟩
  obtain ⟨a, k, h⟩ := exists_split U f hM w
  refine ⟨WithLp.toLp 2 (⟨(coordinateIso U f hM).symm a⟩, k), ?_⟩
  apply hilbertEmbedding_injective U f
  change hilbertEmbedding U f (merged U f hM
    (coordinateIso U f hM ((coordinateIso U f hM).symm a)) k) = w.val
  rw [LinearIsometryEquiv.apply_symm_apply, hilbertEmbedding_merged, h]

/-- The surjective real-linear Banach isometry from the augmented coordinates and K onto M. -/
def forwardIsometry : ClassifiedSpace U f hM ≃ₗᵢ[ℝ] M :=
  LinearIsometryEquiv.ofSurjective ⟨assemble U f hM, assemble_norm U f hM⟩
    (assemble_surjective U f hM)

theorem forwardIsometry_apply (x : ClassifiedSpace U f hM) :
    hilbertEmbedding U f (forwardIsometry U f hM x) =
      (coordinateIso U f hM x.fst.val).val + x.snd.val :=
  hilbertEmbedding_merged U f hM _ _

/-- The complementary summand is exactly the kernel of the intrinsic seminorm. -/
theorem mem_complement_iff (x : M) :
    hilbertEmbedding U f x ∈ K ↔ recover .seminorm x = 0 := by
  let w : S := ⟨hilbertEmbedding U f x, x, rfl⟩
  have hx : fromImage U f w = x := by
    apply hilbertEmbedding_injective U f
    exact hilbertEmbedding_fromImage U f w
  constructor
  · intro h
    let k : K := ⟨w.val, h⟩
    have hk := q_add_complement U f hM (0 : S) k
    have he : fromComplement U f hM k = w := rfl
    change recover .seminorm (fromImage U f (0 + fromComplement U f hM k)) =
      recover .seminorm (fromImage U f 0) at hk
    simpa only [he, zero_add, hx, map_zero, recover_zero .seminorm hM] using hk
  · intro h
    obtain ⟨a, k, he⟩ := exists_split U f hM w
    have hw : fromSpan U f hM a + fromComplement U f hM k = w := Subtype.ext he
    have hq := q_add_complement U f hM (fromSpan U f hM a) k
    change recover .seminorm (fromImage U f (fromSpan U f hM a +
      fromComplement U f hM k)) = _ at hq
    rw [hw, hx, h] at hq
    let b := (coordinateIso U f hM).symm a
    have hb := qJ_eq_intrinsic U f hM b
    change qJ U f hM b = recover .seminorm
      (fromImage U f (fromSpan U f hM (coordinateIso U f hM b))) at hb
    have hb' : coordinateIso U f hM b = a := LinearIsometryEquiv.apply_symm_apply _ _
    rw [hb', ← hq] at hb
    have hzero := (qJ_eq_zero_iff U f hM b).mp hb
    rw [hzero, map_zero] at hb'
    have ha : a.val = 0 := congrArg Subtype.val hb'.symm
    change w.val ∈ K
    rw [← he, ha, zero_add]
    exact k.property

theorem complement_eq_kernel_image :
    (K : Set V) = hilbertEmbedding U f '' {x : M | recover .seminorm x = 0} := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := (show y ∈ S from hy.2)
    exact ⟨x, (mem_complement_iff U f hM x).mp hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_complement_iff U f hM x).mpr hx

theorem norm_eq_h_on_complement (x : M) (hx : hilbertEmbedding U f x ∈ K) :
    ‖x‖ = recover .hilbert x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (recover_nonneg _ _)).mp
  rw [recover_decomposition hM, (mem_complement_iff U f hM x).mp hx]
  ring

theorem norm_fromComplement (k : K) :
    ‖fromImage U f (⟨k.val, k.property.2⟩ : S)‖ = ‖k‖ := by
  rw [norm_eq_h_on_complement U f hM, recover_h_fromImage U f hM]
  · rfl
  · rw [hilbertEmbedding_fromImage]
    exact k.property

/-- Step 2 gives the forward classification for the recovered order, with
the embedding into the analytic ultrapower supplied explicitly. -/
theorem stepTwo :
    (indexSet U f hM).Countable ∧
    (Rows U f hM ⊨ CellGraph.language.completeTheory ℕ) ∧
    TopologicalSpace.SeparableSpace K ∧
    Nonempty (ClassifiedSpace U f hM ≃ₗᵢ[ℝ] M) ∧
    (∀ x : M, hilbertEmbedding U f x ∈ K ↔ recover .seminorm x = 0) ∧
    (∀ x : M, hilbertEmbedding U f x ∈ K → ‖x‖ = recover .hilbert x) := by
  obtain ⟨_, _, _, ht, hc, _, _, _, _⟩ := stepOne U f hM
  exact ⟨hc, ht, complement_separable U f hM, ⟨forwardIsometry U f hM⟩,
    mem_complement_iff U f hM, norm_eq_h_on_complement U f hM⟩

end
end YTheoryNIP.StepTwo
