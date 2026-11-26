import YTheoryNIP.AddHilbertSummand

/-! Relabeling the indexed span and matching its orthogonal complement. -/

namespace YTheoryNIP.CoordinatePowerRelabel

open NormFormula NormFormula.BanachUltrapower Filter StepOne
open OmittedColumnPower HilbertCoordinates UltrapowerMaps
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 800000

variable {Ω I J : Type*} (U : Ultrafilter Ω)
variable [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J]

local notation "C" => OmittedColumn.Columns
local notation "G" => GermOf U

/-- A fixed change of labels induces a bijection of the germ indices. -/
def germCongr {S T : Type*} (e : S ≃ T) : G S ≃ G T where
  toFun := Germ.map e
  invFun := Germ.map e.symm
  left_inv := fun i => Germ.inductionOn i fun f =>
    Germ.coe_eq.mpr (.of_forall fun w => e.symm_apply_apply (f w))
  right_inv := fun i => Germ.inductionOn i fun f =>
    Germ.coe_eq.mpr (.of_forall fun w => e.apply_symm_apply (f w))

private theorem germVector_inner {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : S → H} (hv : Orthonormal ℝ v) [DecidableEq (G S)] (i j : G S) :
    ⟪germVector U v (fun s => (hv.norm_eq_one s).le) i,
      germVector U v (fun s => (hv.norm_eq_one s).le) j⟫ = if i = j then 1 else 0 := by
  classical
  induction i, j using Germ.inductionOn₂ with
  | _ i j =>
    rw [germVector_rep, germVector_rep]
    apply tendsto_nhds_unique (tendsto_inner_ofBounded U _ _)
    apply tendsto_const_nhds.congr'
    by_cases h : (i : G S) = (j : G S)
    · filter_upwards [Germ.coe_eq.mp h] with w hw
      change (if (i : G S) = (j : G S) then (1 : ℝ) else 0) = ⟪v (i w), v (j w)⟫
      rw [if_pos h, orthonormal_iff_ite.mp hv, if_pos hw]
    · filter_upwards [U.eventually_not.mpr (h ∘ Germ.coe_eq.mpr)] with w hw
      change (if (i : G S) = (j : G S) then (1 : ℝ) else 0) = ⟪v (i w), v (j w)⟫
      rw [if_neg h, orthonormal_iff_ite.mp hv, if_neg hw]

theorem indexed_orthonormal :
    Orthonormal ℝ (indexedFamily U (I := I)) := by
  classical
  rw [orthonormal_iff_ite]
  let v₀ := Sum.elim (row : I → OmittedColumn.Space I) col
  have hv : Orthonormal ℝ v₀ := coordinates_orthonormal I (C I)
  let f : G I ⊕ G (C I) → G (I ⊕ C I) := Sum.elim (Germ.map Sum.inl) (Germ.map Sum.inr)
  have hf : Function.Injective f := by
    rintro (a | a) (b | b)
    all_goals
      induction a, b using Germ.inductionOn₂ with
      | _ a b =>
        intro h
        have h' := Germ.coe_eq.mp h
        first
        | exact congrArg Sum.inl (Germ.coe_eq.mpr (h'.mono fun _ hx => Sum.inl.inj hx))
        | exact congrArg Sum.inr (Germ.coe_eq.mpr (h'.mono fun _ hx => Sum.inr.inj hx))
        | exact False.elim (h'.exists.elim fun _ hx => by cases hx)
  have h (i : G I ⊕ G (C I)) :
      indexedFamily U i = germVector U v₀ (fun s => (hv.norm_eq_one s).le) (f i) := by
    rcases i with a | a
    all_goals induction a using Germ.inductionOn with | _ a => rfl
  intro i j
  rw [h i, h j, germVector_inner U hv, hf.eq_iff]
  by_cases he : i = j <;> simp [he]

def axis (i : G I ⊕ G (C I)) : A (I := I) U :=
  ⟨indexedFamily U i, indexed_mem_A U i⟩

private theorem axis_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range (axis U (I := I))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hd : x.val ∈ D U := (mem_D_iff U _).mpr fun i =>
    (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hd _ x.property)

def indexedBasis : HilbertBasis (G I ⊕ G (C I)) ℝ (A (I := I) U) :=
  @HilbertBasis.mkOfOrthogonalEqBot _ _ _ (A (I := I) U) _ _
    (isClosed_A (I := I) U).completeSpace_coe
    (axis U) (indexed_orthonormal U) (axis_orthogonal_eq_bot U)

theorem indexedBasis_apply (i : G I ⊕ G (C I)) :
    indexedBasis U i = axis U i :=
  congrFun (@HilbertBasis.coe_mkOfOrthogonalEqBot _ _ _ (A (I := I) U) _ _
    (isClosed_A (I := I) U).completeSpace_coe
    (axis U) (indexed_orthonormal U) (axis_orthogonal_eq_bot U)) i

theorem indexedBasis_val (i : G I ⊕ G (C I)) :
    (indexedBasis U i).val = indexedFamily U i :=
  congrArg Subtype.val (indexedBasis_apply U i)

private theorem reindex_unit {S T : Type*} (e : S ≃ T) (i : S) :
    reindexL2 e (unit i) = unit (e i) := by
  classical
  apply lp.ext
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [reindexL2_apply, unit_apply, unit_apply, e.injective.eq_iff]

private theorem unit_eq_single {S : Type*} [DecidableEq S] (i : S) :
    unit i = lp.single 2 i 1 := by
  apply lp.ext
  funext j
  rw [unit_apply, lp.single_apply, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The indexed span has the Hilbert isometry prescribed by a bijection of its axes. -/
def spanIso (e : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J))) :
    A (I := I) U ≃ₗᵢ[ℝ] A (I := J) U :=
  (indexedBasis U).repr.trans ((reindexL2 e).trans (indexedBasis U).repr.symm)

theorem spanIso_axis (e : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J))) (i : G I ⊕ G (C I)) :
    (spanIso U e (axis U i)).val = indexedFamily U (e i) := by
  classical
  let B := indexedBasis U (I := I)
  let B' := indexedBasis U (I := J)
  have hb : B.repr (axis U i) = unit i := by
    rw [← indexedBasis_apply U i]
    change B.repr (B i) = unit i
    rw [B.repr_self, unit_eq_single]
  have hb' : B'.repr.symm (unit (e i)) = axis U (e i) := by
    rw [← indexedBasis_apply U (e i)]
    change B'.repr.symm (unit (e i)) = B' (e i)
    rw [unit_eq_single, B'.repr_symm_single]
  change (B'.repr.symm (reindexL2 e (B.repr (axis U i)))).val = _
  rw [hb, reindex_unit, hb']
  rfl

private def coordinateIso (e : I ≃ J) (f : C I ≃ C J) :
    OmittedColumn.Space I ≃ₗᵢ[ℝ] OmittedColumn.Space J :=
  (reindexL2 e).withLpProdCongr 2 (reindexL2 f)

private theorem coordinateIso_row (e : I ≃ J) (f : C I ≃ C J) (i : I) :
    coordinateIso e f (row i) = row (e i) := by
  change WithLp.toLp 2 (reindexL2 e (unit i), reindexL2 f 0) = _
  rw [reindex_unit, map_zero]
  rfl

private theorem coordinateIso_col (e : I ≃ J) (f : C I ≃ C J) (i : C I) :
    coordinateIso e f (col i) = col (f i) := by
  change WithLp.toLp 2 (reindexL2 e 0, reindexL2 f (unit i)) = _
  rw [reindex_unit, map_zero]
  rfl

private def coordinatePowerIso (e : I ≃ J) (f : C I ≃ C J) :
    Power (I := I) U ≃ₗᵢ[ℝ] Power (I := J) U :=
  mapIsometryEquiv U (coordinateIso e f)

private theorem coordinatePowerIso_axis (e : I ≃ J) (f : C I ≃ C J) (i : G I ⊕ G (C I)) :
    coordinatePowerIso U e f (indexedFamily U i) =
      indexedFamily U ((germCongr U e).sumCongr (germCongr U f) i) := by
  rcases i with i | i
  · induction i using Germ.inductionOn with
    | _ a =>
      change mapIsometry U (fun _ => (coordinateIso e f).toLinearIsometry)
        (indexedRow U (a : G I)) = indexedRow U ((fun w => e (a w)) : G J)
      simp only [indexedRow, germVector_rep, mapIsometry_ofBounded]
      exact ofBounded_eq_of_eventuallyEq U (.of_forall fun w => coordinateIso_row e f (a w))
  · induction i using Germ.inductionOn with
    | _ a =>
      change mapIsometry U (fun _ => (coordinateIso e f).toLinearIsometry)
        (indexedCol U (a : G (C I))) = indexedCol U ((fun w => f (a w)) : G (C J))
      simp only [indexedCol, germVector_rep, mapIsometry_ofBounded]
      exact ofBounded_eq_of_eventuallyEq U (.of_forall fun w => coordinateIso_col e f (a w))

private theorem coordinatePowerIso_map_span (e : I ≃ J) (f : C I ≃ C J) :
    (A (I := I) U).map (coordinatePowerIso U e f).toLinearEquiv.toLinearMap = A U := by
  let T := coordinatePowerIso U e f
  let E := (germCongr U e).sumCongr (germCongr U f)
  change (A U).map T.toLinearEquiv.toLinearMap = _
  unfold A
  have h : T '' Set.range (indexedFamily U (I := I)) = Set.range (indexedFamily U (I := J)) := by
    rw [← Set.range_comp]
    have hf : (T ∘ indexedFamily U : G I ⊕ G (C I) → Power (I := J) U) = indexedFamily U ∘ E :=
      funext (coordinatePowerIso_axis U e f)
    rw [hf, E.surjective.range_comp]
  have hm := Submodule.map_span T.toLinearEquiv.toLinearMap (Set.range (indexedFamily U (I := I)))
  rw [show T.toLinearEquiv.toLinearMap '' Set.range (indexedFamily U (I := I)) =
    Set.range (indexedFamily U (I := J)) from h] at hm
  apply SetLike.coe_injective
  change T.toHomeomorph '' closure (Submodule.span ℝ (Set.range (indexedFamily U (I := I))) : Set (Power (I := I) U)) =
    closure (Submodule.span ℝ (Set.range (indexedFamily U (I := J))) : Set (Power (I := J) U))
  rw [T.toHomeomorph.image_closure]
  congr 1
  exact congrArg (fun p : Submodule ℝ (Power (I := J) U) => (p : Set (Power (I := J) U))) hm

/-- A fixed coordinate bijection matches the invisible Hilbert subspaces. -/
def complementIso (e : I ≃ J) (f : C I ≃ C J) : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U := by
  let T := coordinatePowerIso U e f
  have h := (A (I := I) U).map_orthogonal_equiv T
  rw [coordinatePowerIso_map_span U e f] at h
  exact (T.submoduleMap (D (I := I) U)).trans (LinearIsometryEquiv.ofEq _ _ h)

def split {S : Type*} [LinearOrder S] [OrderBot S] :
    Power (I := S) U ≃ₗᵢ[ℝ] WithLp 2 (A (I := S) U × D (I := S) U) :=
  letI : CompleteSpace (A (I := S) U) := (isClosed_A (I := S) U).completeSpace_coe
  (A (I := S) U).orthogonalDecomposition

theorem split_symm {S : Type*} [LinearOrder S] [OrderBot S]
    (a : A (I := S) U) (d : D (I := S) U) :
    (split U).symm (WithLp.toLp 2 (a,d)) = a.val + d.val := by
  unfold split
  rw [Submodule.orthogonalDecomposition_symm_apply]
  rfl

def hilbertRelabel (e : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J)))
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) : Power (I := I) U ≃ₗᵢ[ℝ] Power (I := J) U :=
  (split U).trans (((spanIso U e).withLpProdCongr 2 d).trans (split U).symm)

theorem hilbertRelabel_axis (e : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J)))
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (i : G I ⊕ G (C I)) :
    hilbertRelabel U e d (indexedFamily U i) = indexedFamily U (e i) := by
  have h : split U (indexedFamily U i) = WithLp.toLp 2 (axis U i, 0) := by
    apply (split U).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, split_symm, Submodule.coe_zero, add_zero]
    rfl
  change (split U).symm (((spanIso U e).withLpProdCongr 2 d) (split U (indexedFamily U i))) = _
  rw [h]
  change (split U).symm (WithLp.toLp 2 (spanIso U e (axis U i), d 0)) = _
  rw [map_zero, split_symm, Submodule.coe_zero, add_zero, spanIso_axis]

theorem hilbertRelabel_complement (e : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J)))
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (z : D (I := I) U) :
    hilbertRelabel U e d z.val = (d z).val := by
  have h : split U z.val = WithLp.toLp 2 (0,z) := by
    apply (split U).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, split_symm, Submodule.coe_zero, zero_add]
  change (split U).symm (((spanIso U e).withLpProdCongr 2 d) (split U z.val)) = _
  rw [h]
  change (split U).symm (WithLp.toLp 2 (spanIso U e 0, d z)) = _
  rw [map_zero, split_symm, Submodule.coe_zero, zero_add]

private theorem reindexL2_symm {S T : Type*} (f : S ≃ T) : (reindexL2 f).symm = reindexL2 f.symm := by
  ext x i
  have hh := reindexL2_apply f ((reindexL2 f).symm x) i
  rw [LinearIsometryEquiv.apply_symm_apply] at hh
  have hr := reindexL2_apply f.symm x (f i)
  rw [Equiv.symm_apply_apply] at hr
  exact hh.symm.trans hr.symm

theorem hilbertRelabel_symm_apply (e : (G I ⊕ G (C I)) ≃ (G J ⊕ G (C J)))
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (z : Power (I := J) U) :
    (hilbertRelabel U e d).symm z = hilbertRelabel U e.symm d.symm z := by
  change (split U).symm (((spanIso U e).symm.withLpProdCongr 2 d.symm) (split U z)) =
    (split U).symm (((spanIso U e.symm).withLpProdCongr 2 d.symm) (split U z))
  have hs : (spanIso U e).symm = spanIso U e.symm := by
    unfold spanIso
    simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm, reindexL2_symm]
    rfl
  rw [hs]

end
end YTheoryNIP.CoordinatePowerRelabel
