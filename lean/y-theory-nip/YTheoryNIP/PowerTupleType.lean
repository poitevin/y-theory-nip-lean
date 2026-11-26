import YTheoryNIP.PowerBackAndForth
import YTheoryNIP.GramIsometry

/-! Complete Banach types from indexed coefficients and the full Hilbert Gram matrix. -/

namespace YTheoryNIP.PowerTupleType

open NormFormula NormFormula.BanachUltrapower Filter
open OmittedColumnPower CoordinatePowerRelabel OrderPowerTypes
open FinitePowerCoordinates CoordinatePositions UltrapowerMaps
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula PowerBackAndForth
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 1500000

variable (U : Ultrafilter ℕ)

local notation "G" => GermOf U ℕ
local notation "P" => Power (I := ℕ) U
local notation "B" => Carrier ℝ U ℕ
local notation "Ax" => AxisIndex U ℕ
local notation "BP" => BanachBallPower.analyticPowerPre U (OmittedColumn.BanachSum ℕ ℝ)
local notation "pic" => AddHilbertSummand.picture (I := ℕ) U ℝ

/-- Every finite tuple of labels from the indicated set has the same complete order type. -/
def Matches (s : Set G) (e : G ≃ G) : Prop :=
  ∀ {n : ℕ} (a : Fin n → G), Set.range a ⊆ s → SameType a (e ∘ a)

private theorem coeff_project (z : P) (i : Ax) :
    ⟪(split U z).fst, indexedBasis U i⟫ = ⟪z, indexedFamily U i⟫ := by
  have hz : z = (split U z).fst.val + (split U z).snd.val := by
    calc
      z = (split U).symm (split U z) := ((split U).symm_apply_apply z).symm
      _ = _ := split_symm U _ _
  conv_rhs => rw [hz, inner_add_left]
  rw [(mem_D_iff U _).mp (split U z).snd.property i, add_zero]
  change ⟪(split U z).fst.val, (indexedBasis U i).val⟫ = _
  rw [indexedBasis_val]

/-- Vanishing beyond the indicated labels is enough for approximation by
finite positions containing only those labels. -/
theorem mem_closure_supported (s : Set G) (z : P)
    (hz : ∀ i : Ax, label U i ∉ s → ⟪z,indexedFamily U i⟫ = 0) :
    z ∈ (supported U s).topologicalClosure := by
  let W := (supported U s).topologicalClosure
  let v := split U z
  have hs : HasSum (fun i : Ax => (indexedBasis U).repr v.fst i • (indexedBasis U i).val) v.fst.val := by
    exact ((indexedBasis U).hasSum_repr v.fst).mapL (A (I := ℕ) U).subtypeL
  have hw (i : Ax) : (indexedBasis U).repr v.fst i • (indexedBasis U i).val ∈ W := by
    by_cases hi : label U i ∈ s
    · apply W.smul_mem
      rw [indexedBasis_val]
      exact Submodule.le_topologicalClosure _ (supported_axis U s i hi)
    · rw [HilbertBasis.repr_apply_apply, real_inner_comm]
      change ⟪(split U z).fst,indexedBasis U i⟫ • (indexedBasis U i).val ∈ W
      rw [coeff_project, hz i hi, zero_smul]
      exact W.zero_mem
  have hv : v.fst.val ∈ W :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
      (.of_forall fun t => W.sum_mem fun i _ => hw i)
  have hd : v.snd.val ∈ W := Submodule.le_topologicalClosure _ ((show D (I := ℕ) U ≤ supported U s from le_sup_right) v.snd.property)
  have he : z = v.fst.val + v.snd.val := by
    rw [← split_symm U v.fst v.snd]
    exact ((split U).symm_apply_apply z).symm
  rw [he]
  exact W.add_mem hv hd

/-- The same approximation holds in the equivalent augmented Banach norm. -/
theorem mem_closure_subspace (s : Set G) (x : B)
    (hx : (pic x).fst ∈ (supported U s).topologicalClosure) :
    x ∈ (subspace ℝ U ℕ s).topologicalClosure := by
  let E := (pictureContinuous ℝ U ℕ).toHomeomorph.trans
    (WithLp.homeomorphProd 2 P (BanachUltrapower U ℝ))
  let Q := (supported U s : Set P) ×ˢ (Set.univ : Set (BanachUltrapower U ℝ))
  have hp : (subspace ℝ U ℕ s : Set B) = E ⁻¹' Q := by
    ext y
    exact ⟨fun hy => ⟨hy,trivial⟩,fun hy => hy.1⟩
  change x ∈ closure (subspace ℝ U ℕ s : Set B)
  rw [hp, ← E.preimage_closure]
  dsimp only [Q]
  rw [closure_prod_eq, closure_univ]
  exact ⟨hx,trivial⟩

private def relabelCL (e : G ≃ G) (he : e ⊥ = ⊥) (d : D (I := ℕ) U ≃ₗᵢ[ℝ] D (I := ℕ) U) :
    B ≃L[ℝ] B :=
  (pictureContinuous ℝ U ℕ).trans
    (((transport U e he d).withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ (BanachUltrapower U ℝ))).toContinuousLinearEquiv.trans
      (pictureContinuous ℝ U ℕ).symm)

private theorem relabelCL_apply (p : Position (I := ℕ) (J := ℕ) U)
    (d : D (I := ℕ) U ≃ₗᵢ[ℝ] D (I := ℕ) U) (x : B) :
    relabelCL U p.labels p.bot_eq d x = relabel ℝ U d p x := rfl

private theorem exists_position {n : ℕ} (s : Set G) (e : G ≃ G) (he : e ⊥ = ⊥)
    (hs : Matches U s e) (x : Fin n → B) (hx : ∀ i, x i ∈ subspace ℝ U ℕ s) :
    ∃ p : Position (I := ℕ) (J := ℕ) U, p.labels = e ∧
      ∀ i, x i ∈ subspace ℝ U ℕ (Set.range p.left) := by
  classical
  have hx' (i : Fin n) : (pic (x i)).fst ∈ supported U s := hx i
  choose m a ha hb using fun i => exists_finite_support_subset U _ (hx' i)
  let t := Finset.univ.biUnion (fun i => Finset.univ.image (a i))
  let v := (Fintype.equivFin ↥t).symm
  let c : Fin (Fintype.card ↥t) → G := fun i => (v i).val
  have hr : Set.range c = ↑t := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact (v k).property
    · intro hy
      obtain ⟨k,hk⟩ := v.surjective ⟨y,hy⟩
      exact ⟨k,congrArg Subtype.val hk⟩
  have ht : Set.range c ⊆ s := by
    rw [hr]
    intro y hy
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    exact ha i ⟨k,rfl⟩
  refine ⟨⟨_,c,e,he,hs c ht⟩,rfl,fun i => ?_⟩
  apply subspace_mono ℝ U (s := Set.range (a i)) ?_ (hb i)
  rw [hr]
  rintro _ ⟨k,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

/-- Finite positions on the matched labels are dense in the indicated closed
subspace. Continuity then gives agreement for all formulas, with quantifiers. -/
theorem formula_eq_of_relabel (hU : (U : Filter ℕ) ≤ atTop)
    (s : Set G) (e : G ≃ G) (he : e ⊥ = ⊥) (hs : Matches U s e)
    (d : D (I := ℕ) U ≃ₗᵢ[ℝ] D (I := ℕ) U)
    {n : ℕ} {Γ : Context language n} (φ : Formula language Γ)
    (x y : Prestructure.Assignment BP Γ)
    (hx : ∀ i, (x i).val ∈ (subspace ℝ U ℕ s).topologicalClosure)
    (hy : ∀ i, relabelCL U e he d (x i).val = (y i).val) :
    φ.realize BP x = φ.realize BP y := by
  let V := subspace ℝ U ℕ s
  let C := V.topologicalClosure
  let R := relabelCL U e he d
  have hnormV (w : B) (hw : w ∈ V) : ‖R w‖ = ‖w‖ := by
    obtain ⟨p,hp,hmem⟩ := exists_position U s e he hs (fun _ : Fin 1 => w) (fun _ => hw)
    have hR : R w = relabel ℝ U d p w := by
      subst e
      exact relabelCL_apply U p d w
    rw [hR]
    exact relabel_norm ℝ U d hU p (hmem 0)
  have hnorm (w : B) (hw : w ∈ C) : ‖R w‖ = ‖w‖ := by
    change w ∈ closure (V : Set B) at hw
    exact closure_minimal (fun z hz => hnormV z hz)
      (isClosed_eq R.continuous.norm continuous_norm) hw
  let left := BanachBallPower.ballEmbedding C.subtypeₗᵢ
  let g : C →ₗᵢ[ℝ] B := ⟨R.toLinearMap.comp C.subtype, fun z => hnorm z.val z.property⟩
  let right := BanachBallPower.ballEmbedding g
  let j : V →ₗᵢ[ℝ] C := ⟨Submodule.inclusion (Submodule.le_topologicalClosure V),fun _ => rfl⟩
  let incl := BanachBallPower.ballEmbedding j
  have hj : DenseRange j := (denseRange_inclusion_iff (Submodule.le_topologicalClosure V)).mpr Set.Subset.rfl
  have hd : DenseRange (incl.mapAssignment (Γ := Γ)) :=
    DenseRange.piMap fun i => denseRange_rationalNormBallMap j hj (Γ i)
  let z : (BanachBallPower.banachPre ↥C).Assignment Γ := fun i =>
    ⟨⟨(x i).val,hx i⟩,(x i).property⟩
  have hleft : left.mapAssignment z = x := by funext i; exact Subtype.ext rfl
  have hright : right.mapAssignment z = y := by funext i; exact Subtype.ext (hy i)
  rw [← hleft, ← hright]
  apply isClosed_property hd (isClosed_eq
    ((φ.realize_uniformContinuous _).continuous.comp left.mapAssignment_continuous)
    ((φ.realize_uniformContinuous _).continuous.comp right.mapAssignment_continuous)) ?_ z
  intro c
  obtain ⟨p,hp,hmem⟩ := exists_position U s e he hs (fun i => (c i).val.val) (fun i => (c i).val.property)
  let Q := ballPosition ℝ U d hU p
  let v : Q.P.Assignment Γ := fun i => ⟨⟨(c i).val.val,hmem i⟩,(c i).property⟩
  have hmatch : Alignment.Matched (positions ℝ U d hU) (left.mapAssignment (incl.mapAssignment c))
      (right.mapAssignment (incl.mapAssignment c)) := by
    refine ⟨Q,⟨p,rfl⟩,v,?_,?_⟩
    · funext i
      exact Subtype.ext rfl
    · funext i
      apply Subtype.ext
      change R (c i).val.val = relabel ℝ U d p (c i).val.val
      subst e
      exact relabelCL_apply U p d _
  exact Alignment.realizes_eq (positions ℝ U d hU) (positions_forth ℝ U d hU)
    (positions_back ℝ U d hU) φ _ _ hmatch

/-- The Hilbert picture of the augmented Banach ultrapower splits off the
least column, which has no effect on the ordered-pair seminorm. -/
abbrev picture := AddHilbertSummand.picture (I := ℕ) U ℝ

/-- A coefficient of the indexed part, with the least column stored
separately by the Hilbert picture. -/
def coeff (x : B) (i : Ax) : ℝ := ⟪(picture U x).fst, indexedFamily U i⟫

private theorem span_send (e : G ≃ G) (he : e ⊥ = ⊥) (x y : P)
    (h : ∀ i : Ax, ⟪x,indexedFamily U i⟫ = ⟪y,indexedFamily U (axesEquiv U e he i)⟫) :
    spanIso U (axesEquiv U e he) (split U x).fst = (split U y).fst := by
  classical
  let E := axesEquiv U e he
  let v := spanIso U E
  let R := (indexedBasis U (I := ℕ)).repr
  apply R.injective
  apply lp.ext
  funext j
  obtain ⟨i,rfl⟩ := E.surjective j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  have haxis : v (indexedBasis U i) = indexedBasis U (E i) := by
    apply Subtype.ext
    rw [indexedBasis_val U (E i), indexedBasis_apply U i]
    exact spanIso_axis U E i
  change ⟪indexedBasis U (E i),v (split U x).fst⟫ =
    ⟪indexedBasis U (E i),(split U y).fst⟫
  calc
    _ = ⟪indexedBasis U i,(split U x).fst⟫ := by rw [← haxis, LinearIsometryEquiv.inner_map_map]
    _ = ⟪x,indexedFamily U i⟫ := (real_inner_comm _ _).trans (coeff_project U x i)
    _ = ⟪y,indexedFamily U (E i)⟫ := h i
    _ = _ := (coeff_project U y (E i)).symm.trans (real_inner_comm _ _)

/-- Agreement of full Gram matrices and corresponding indexed coefficients,
with matching finite order types on the support, implies full formula
agreement in the ultrapower. -/
theorem formula_eq_of_coeff_gram (hU : (U : Filter ℕ) ≤ atTop)
    (s : Set G) (e : G ≃ G) (he : e ⊥ = ⊥) (hs : Matches U s e)
    {n : ℕ} {Γ : Context language n} (φ : Formula language Γ) (x y : Prestructure.Assignment BP Γ)
    (hout : ∀ i (v : Ax), label U v ∉ s → coeff U (x i).val v = 0)
    (hcoeff : ∀ i (v : Ax),
      coeff U (x i).val v = coeff U (y i).val (axesEquiv U e he v))
    (hzero : ∀ i, (picture U (x i).val).snd = (picture U (y i).val).snd)
    (hgram : ∀ i j, ⟪picture U (x i).val,picture U (x j).val⟫ =
      ⟪picture U (y i).val,picture U (y j).val⟫) :
    φ.realize BP x = φ.realize BP y := by
  let X i := split U (picture U (x i).val).fst
  let Y i := split U (picture U (y i).val).fst
  let L := spanIso U (axesEquiv U e he)
  have hsnd (i j : Fin n) : ⟪(X i).snd,(X j).snd⟫ = ⟪(Y i).snd,(Y j).snd⟫ := by
    have hg := hgram i j
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hg
    change ⟪(picture U (x i).val).fst,(picture U (x j).val).fst⟫ +
      ⟪(picture U (x i).val).snd,(picture U (x j).val).snd⟫ =
      ⟪(picture U (y i).val).fst,(picture U (y j).val).fst⟫ +
      ⟪(picture U (y i).val).snd,(picture U (y j).val).snd⟫ at hg
    rw [hzero i,hzero j, add_right_cancel_iff] at hg
    have preserves_inner (a b : P) : ⟪split U a,split U b⟫ = ⟪a,b⟫ :=
      inner_eq_of_norm_add ((split U).norm_map a) ((split U).norm_map b)
        (by rw [← map_add]; exact (split U).norm_map _)
    have hsplit := (preserves_inner _ _).trans (hg.trans (preserves_inner _ _).symm)
    change ⟪X i,X j⟫ = ⟪Y i,Y j⟫ at hsplit
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hsplit
    change ⟪(X i).fst,(X j).fst⟫ + ⟪(X i).snd,(X j).snd⟫ =
      ⟪(Y i).fst,(Y j).fst⟫ + ⟪(Y i).snd,(Y j).snd⟫ at hsplit
    have hfst (k : Fin n) : L (X k).fst = (Y k).fst :=
      span_send U e he _ _ (hcoeff k)
    have hinner : ⟪(X i).fst,(X j).fst⟫ = ⟪(Y i).fst,(Y j).fst⟫ :=
      inner_eq_of_norm_add (by rw [← hfst i]; exact (L.norm_map _).symm)
        (by rw [← hfst j]; exact (L.norm_map _).symm)
        (by rw [← hfst i, ← hfst j, ← map_add]; exact (L.norm_map _).symm)
    rw [hinner, add_left_cancel_iff] at hsplit
    exact hsplit
  obtain ⟨d,hd⟩ := exists_linearIsometryEquiv_of_gram_eq (fun i => (X i).snd) (fun i => (Y i).snd) hsnd
  apply formula_eq_of_relabel U hU s e he hs d φ x y
  · intro i
    exact mem_closure_subspace U s _ (mem_closure_supported U s _ (hout i))
  · intro i
    apply (picture U).injective
    change _ = picture U (y i).val
    have hr : picture U (relabelCL U e he d (x i).val) =
        WithLp.toLp 2 (transport U e he d (picture U (x i).val).fst, (picture U (x i).val).snd) := by
      exact (picture U).apply_symm_apply _
    rw [hr,hzero i]
    apply WithLp.ofLp_injective 2
    change (transport U e he d (picture U (x i).val).fst, (picture U (y i).val).snd) =
      ((picture U (y i).val).fst, (picture U (y i).val).snd)
    refine Prod.ext ?_ rfl
    change transport U e he d (picture U (x i).val).fst = (picture U (y i).val).fst
    apply (split U).injective
    change (split U) ((split U).symm ((L.withLpProdCongr 2 d) (X i))) = Y i
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    change (L (X i).fst, d (X i).snd) = ((Y i).fst,(Y i).snd)
    exact Prod.ext (span_send U e he _ _ (hcoeff i)) (hd i)

end
end YTheoryNIP.PowerTupleType
