import YTheoryNIP.AuxiliaryOrbitBackAndForth
import YTheoryNIP.ElementaryUltrapower

/-! Reconstructing the standard auxiliary carriers from a complete model. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples Filter Set
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

universe u

variable {S H : Type u} [LinearOrder S] [Nonempty S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : Axes S H} {M : Structure.{0,0,0,u} language}
  (e : ElementaryEmbedding M.toPrestructure (standard A).toPrestructure)

private def ballValue (r : ℚ≥0) (x : M.Carrier (some r)) : H :=
  (e (some r) x : RationalNormBall H r).val

private theorem ballValue_isometry (r : ℚ≥0) : Isometry (ballValue e r) :=
  Isometry.of_dist_eq (e.toEmbedding.isometry (some r)).dist_eq

private theorem ballValue_bound (r : ℚ≥0) (x : M.Carrier (some r)) :
    ‖ballValue e r x‖ ≤ (r : ℝ) :=
  (e (some r) x : RationalNormBall H r).property

private def widen {r R : ℚ≥0} (h : r ≤ R) (x : M.Carrier (some r)) : M.Carrier (some R) :=
  M.functionInterpretation (.hilbert (.inclusion h)) (fun _ => x)

private theorem ballValue_widen {r R : ℚ≥0} (h : r ≤ R) (x : M.Carrier (some r)) :
    ballValue e R (widen h x) = ballValue e r x :=
  congrArg Subtype.val (e.toEmbedding.map_function (.hilbert (.inclusion h)) (fun _ => x))

private def inclusionDistance {r T : ℚ≥0} (h : r ≤ T) :
    Formula language (Context.cons (some r) (HUnary T)) :=
  .distance (.func (.hilbert (.inclusion h)) (fun _ => .variable (.ofIndex 0)))
    (.variable (.ofIndex 1))

private def smallTruth (a : ℝ) (ha : 0 < a) : TruthValue :=
  ⟨min 1 a, ⟨le_min zero_le_one ha.le, min_le_left _ _⟩⟩

private theorem exists_ballValue_radius
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R)))
    (r R : ℚ≥0) (x : M.Carrier (some R)) (hx : ‖ballValue e R x‖ ≤ (r : ℝ)) :
    ∃ y, ballValue e r y = ballValue e R x := by
  let T := max r R
  let x' := widen (le_max_right r R) x
  have hx' : ballValue e T x' = ballValue e R x := ballValue_widen e _ x
  let h : r ≤ T := le_max_left r R
  let φ := inclusionDistance h
  let M' := M.toPrestructure
  let N := (standard A).toPrestructure
  let t : Formula language (HUnary T) := .iInf (some r) φ
  have ht := e.isElementary t (fun _ => x')
  let y₀ : RationalNormBall H r := ⟨ballValue e R x,hx⟩
  have ht' : t.realize N (e.toEmbedding.mapAssignment (fun _ => x')) = ⊥ := by
    apply le_antisymm _ bot_le
    apply (iInf_le _ y₀).trans
    apply le_of_eq
    change normalizedDistance N (some T)
      (N.functionInterpretation (.hilbert (.inclusion h)) (fun _ => y₀))
      (e (some T) x') = ⊥
    have he : N.functionInterpretation (.hilbert (.inclusion h)) (fun _ => y₀) = e (some T) x' := by
      apply Subtype.ext
      exact hx'.symm
    rw [he]
    apply Subtype.ext
    simp [normalizedDistance]
  have hinf : (⨅ y : M'.Carrier (some r),
      normalizedDistance M' (some T) (widen h y) x') = ⊥ := ht.trans ht'
  letI := complete r
  have closed : IsClosed (range (ballValue e r)) :=
    (ballValue_isometry e r).isUniformInducing.isComplete_range.isClosed
  have hmem : ballValue e R x ∈ closure (range (ballValue e r)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let b := IntrinsicFormula.boundary T
    have hb : 0 < b := by
      unfold b IntrinsicFormula.boundary
      exact_mod_cast rationalBallMetricBound_pos T
    let δ := smallTruth (ε / b) (div_pos hε hb)
    have hδ : (⊥ : TruthValue) < δ := lt_min zero_lt_one (div_pos hε hb)
    have hi : (⨅ y : M'.Carrier (some r),
        normalizedDistance M' (some T) (widen h y) x') < δ := hinf ▸ hδ
    obtain ⟨y, hy⟩ := iInf_lt_iff.mp hi
    refine ⟨ballValue e r y,mem_range_self y,?_⟩
    have hy' : (normalizedDistance M' (some T) (widen h y) x' : ℝ) < ε / b :=
      (show (normalizedDistance M' (some T) (widen h y) x' : ℝ) < (δ : ℝ) from hy).trans_le
        (min_le_right _ _)
    rw [normalizedDistance_coe,NNReal.coe_div,coe_nndist] at hy'
    have hd := (ballValue_isometry e T).dist_eq (widen h y) x'
    rw [ballValue_widen e h y,hx'] at hd
    rw [dist_comm,hd]
    exact (div_lt_div_iff_of_pos_right hb).mp hy'
  rwa [closed.closure_eq] at hmem

private def vectorSet : Set H := {v | ∃ (r : ℚ≥0) (x : M.Carrier (some r)), ballValue e r x = v}

private theorem vectorSet_radius
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R)))
    (r : ℚ≥0) {x : H} (hx : x ∈ vectorSet e) (hr : ‖x‖ ≤ (r : ℝ)) :
    x ∈ range (ballValue e r) := by
  obtain ⟨R,y,rfl⟩ := hx
  exact exists_ballValue_radius e complete r R y hr

private theorem vectorSet_zero : (0 : H) ∈ vectorSet e := by
  let t := Function.hilbert (.zero 0)
  refine ⟨0,M.functionInterpretation t (fun i => i.elim0),?_⟩
  exact congrArg Subtype.val (e.toEmbedding.map_function t (fun i => i.elim0))

private theorem vectorSet_add {x y : H}
    (hx : x ∈ vectorSet e) (hy : y ∈ vectorSet e) : x + y ∈ vectorSet e := by
  obtain ⟨r,x,rfl⟩ := hx
  obtain ⟨s,y,rfl⟩ := hy
  let f := Function.hilbert (.add r s)
  let Δ : Context language 2 := fun i => some (![r,s] i)
  let a : M.Assignment Δ :=
    Fin.cons (α := fun i => M.Carrier (Δ i)) x
      (Fin.cons (α := fun i : Fin 1 => M.Carrier (Δ i.succ)) y (fun i => i.elim0))
  exact ⟨r+s,M.functionInterpretation f a,
    congrArg Subtype.val (e.toEmbedding.map_function f a)⟩

private theorem vectorSet_rat (q : ℚ) {x : H} (hx : x ∈ vectorSet e) :
    (q : ℝ) • x ∈ vectorSet e := by
  obtain ⟨r,x,rfl⟩ := hx
  let f := Function.hilbert (.smul q r)
  exact ⟨_,M.functionInterpretation f (fun _ => x),
    congrArg Subtype.val (e.toEmbedding.map_function f (fun _ => x))⟩

private theorem vectorSet_closed
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    IsClosed (vectorSet e) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖ + 1)
  let r : ℚ≥0 := n
  have hr : ‖x‖ + 1 < (r : ℝ) := by exact_mod_cast hn
  letI := complete r
  have closed : IsClosed (range (ballValue e r)) :=
    (ballValue_isometry e r).isUniformInducing.isComplete_range.isClosed
  have h : x ∈ closure (range (ballValue e r)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (min ε 1) (lt_min hε zero_lt_one)
    refine ⟨y,vectorSet_radius e complete r hy ?_,hd.trans_le (min_le_left _ _)⟩
    have h₁ := hd.trans_le (min_le_right ε 1)
    rw [dist_comm,dist_eq_norm] at h₁
    linarith [norm_sub_norm_le y x]
  rw [closed.closure_eq] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨r,y,hy⟩

private def hilbertImage
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) : Submodule ℝ H where
  carrier := vectorSet e
  zero_mem' := vectorSet_zero e
  add_mem' := vectorSet_add e
  smul_mem' := by
    intro c x hx
    apply (vectorSet_closed e complete).closure_subset_iff.mpr (show
      range (fun q : ℚ => (q : ℝ) • x) ⊆ vectorSet e from by
        rintro _ ⟨q,rfl⟩
        exact vectorSet_rat e q hx)
    have hd : c ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast c
    have hf : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
    simpa only [← Set.range_comp, Function.comp_def] using mem_closure_image hf.continuousAt hd

private def imageBall
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) (r : ℚ≥0)
    (x : M.Carrier (some r)) : RationalNormBall (hilbertImage e complete) r :=
  ⟨⟨ballValue e r x,⟨r,x,rfl⟩⟩,ballValue_bound e r x⟩

private theorem imageBall_bijective
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) (r : ℚ≥0) :
    Function.Bijective (imageBall e complete r) := by
  constructor
  · intro x y h
    exact e.toEmbedding.injective (some r) (Subtype.ext
      (congrArg (fun z : RationalNormBall (hilbertImage e complete) r => z.val.val) h))
  · intro x
    obtain ⟨y,hy⟩ := vectorSet_radius e complete r x.val.property x.property
    exact ⟨y,Subtype.ext (Subtype.ext hy)⟩

@[implicit_reducible] private def indexOrder : LinearOrder (M.Carrier none) :=
  @LinearOrder.lift' (M.Carrier none) S _ (e none) (e.toEmbedding.injective none)

private def imageAxes
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    Axes (M.Carrier none) (hilbertImage e complete) where
  E i := imageBall e complete 1 (M.functionInterpretation .row (fun _ => i))
  F i := imageBall e complete 1 (M.functionInterpretation .col (fun _ => i))

private def imageSort (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    (r : AuxSort) → M.Carrier r → Carrier (M.Carrier none) (hilbertImage e complete) r
  | none, x => x
  | some r, x => imageBall e complete r x

private def imageIso
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    letI := indexOrder e
    Isomorphism M.toPrestructure (standard (imageAxes e complete)).toPrestructure := by
  letI := indexOrder e
  refine {
    toFun := imageSort e complete
    isometry := ?_
    map_function := ?_
    map_predicate := ?_
    bijective := ?_ }
  · intro r
    cases r with
    | none =>
      apply Isometry.of_dist_eq
      intro x y
      have h := (e.toEmbedding.isometry none).dist_eq x y
      have h₁ := standard_index_dist A (e none x) (e none y)
      have h₂ := standard_index_dist (imageAxes e complete) (imageSort e complete none x)
        (imageSort e complete none y)
      refine h₂.trans (?_ : _ = _)
      rw [← h, h₁]
      simp only [imageSort]
      have he : e none x = e none y ↔ x = y := (e.toEmbedding.injective none).eq_iff
      split_ifs <;> tauto
    | some r => exact Isometry.of_dist_eq (ballValue_isometry e r).dist_eq
  · intro n Γ r f a
    cases f with
    | hilbert f =>
      apply Subtype.ext
      apply Subtype.ext
      have h := congrArg Subtype.val (e.toEmbedding.map_function (.hilbert f) a)
      cases f <;> exact h
    | row =>
      have ha : a = fun _ => a 0 := funext fun i => congrArg a (Subsingleton.elim i 0)
      conv_lhs => rw [ha]
      rfl
    | col =>
      have ha : a = fun _ => a 0 := funext fun i => congrArg a (Subsingleton.elim i 0)
      conv_lhs => rw [ha]
      rfl
  · intro n Γ p a
    cases p
    have h := e.toEmbedding.map_predicate Predicate.lt a
    rw [standard_lt A] at h
    exact h
  · intro r
    cases r with
    | none => exact Function.bijective_id
    | some r => exact imageBall_bijective e complete r

private theorem imageAxes_orthonormal
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R)))
    (hA : Orthonormal ℝ (axisFamily A)) :
    Orthonormal ℝ (axisFamily (imageAxes e complete)) := by
  classical
  let f : M.Carrier none → S := e none
  have hf : Function.Injective f := e.toEmbedding.injective none
  have h (i : M.Carrier none ⊕ M.Carrier none) :
      ((axisFamily (imageAxes e complete) i : hilbertImage e complete) : H) =
        axisFamily A (Sum.map f f i) := by
    cases i with
    | inl i => exact congrArg Subtype.val (e.toEmbedding.map_function .row (fun _ => i))
    | inr i => exact congrArg Subtype.val (e.toEmbedding.map_function .col (fun _ => i))
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪((axisFamily (imageAxes e complete) i : hilbertImage e complete) : H),
    ((axisFamily (imageAxes e complete) j : hilbertImage e complete) : H)⟫ = _
  rw [h,h]
  exact orthonormal_iff_ite.mp (hA.comp (Sum.map f f) (Sum.map_injective.mpr ⟨hf,hf⟩)) i j

private def greaterFormula : Formula language (fun _ : Fin 1 => none) :=
  .iSup none (.predicate .lt (fun i => Fin.cases (.variable (.ofIndex 1))
    (fun _ => .variable (.ofIndex 0)) i))

private theorem imageIndex_noMax [NoMaxOrder S] : letI := indexOrder e; NoMaxOrder (M.Carrier none) := by
  classical
  letI := indexOrder e
  constructor
  intro a
  let orderMap : M.Carrier none → S := e none
  obtain ⟨z,hz⟩ := exists_gt (orderMap a)
  let v (b : M.Carrier none) := M.predicateInterpretation .lt (fun i => Fin.cases a (fun _ => b) i)
  have value (b : M.Carrier none) :
      v b = if orderMap a < orderMap b then falseValue else trueValue := by
    unfold v
    rw [e.toEmbedding.map_predicate,standard_lt A]
    by_cases hh : orderMap a < orderMap b
    · exact (if_pos hh).trans (if_pos hh).symm
    · exact (if_neg hh).trans (if_neg hh).symm
  let ψ : Formula language (Context.cons none (fun _ : Fin 1 => none)) :=
    .predicate .lt (fun i => Fin.cases (.variable (.ofIndex 1)) (fun _ => .variable (.ofIndex 0)) i)
  let N := (standard A).toPrestructure
  let ta := e.toEmbedding.mapAssignment (Γ := fun _ : Fin 1 => none) (fun _ => a)
  have ht := e.isElementary greaterFormula (fun _ => a)
  have htarget : greaterFormula.realize N ta = falseValue := by
    apply le_antisymm
    · exact le_top
    · have h : ψ.realize N (Fin.cons z ta) = falseValue := by
        simp only [ψ,Formula.realize]
        exact if_pos hz
      change falseValue ≤ ⨆ w : N.Carrier none, ψ.realize N (Fin.cons w ta)
      exact (le_of_eq h.symm).trans (le_iSup (fun w : N.Carrier none => ψ.realize N (Fin.cons w ta)) z)
  have hsource : (⨆ b, v b) = falseValue := by
    have hh := ht.trans htarget
    change (⨆ b : M.Carrier none, ψ.realize M.toPrestructure (Fin.cons b (fun _ => a))) = _ at hh
    have hc (b : M.Carrier none) : ψ.realize M.toPrestructure (Fin.cons b (fun _ => a)) = v b := by
      unfold v ψ
      simp only [Formula.realize]
      congr 1
      funext i
      fin_cases i <;> rfl
    simpa only [hc] using hh
  by_contra hn
  have hz0 (b : M.Carrier none) : v b = trueValue := by
    have hn' : ¬ orderMap a < orderMap b := fun h => hn ⟨b,h⟩
    exact (value b).trans (if_neg hn')
  simp only [hz0,iSup_const] at hsource
  have hzero := congrArg (fun x : TruthValue => (x : ℝ)) hsource
  simp only [trueValue_coe,falseValue_coe,zero_ne_one] at hzero

/-- A standard Hilbert-and-order presentation of an auxiliary model. -/
structure HilbertOrderPresentation where
  I : Type u
  H : Type u
  [indexOrder : LinearOrder I]
  [indexNonempty : Nonempty I]
  [indexInfinite : Infinite I]
  [hilbertGroup : NormedAddCommGroup H]
  [hilbertInner : InnerProductSpace ℝ H]
  [hilbertComplete : CompleteSpace H]
  axes : Axes I H
  orthonormal : Orthonormal ℝ (axisFamily axes)

attribute [instance] HilbertOrderPresentation.indexOrder HilbertOrderPresentation.indexNonempty
  HilbertOrderPresentation.indexInfinite HilbertOrderPresentation.hilbertGroup
  HilbertOrderPresentation.hilbertInner HilbertOrderPresentation.hilbertComplete

/-- Every separated model of the auxiliary theory with complete
Hilbert sorts is isomorphic to a standard Hilbert-and-order presentation. -/
theorem exists_standard_hilbert_order (M : Structure.{0,0,0,u} language)
    (hM : Theory.Models theory M.toPrestructure)
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    ∃ P : HilbertOrderPresentation.{u},
      Nonempty (Isomorphism M.toPrestructure (standard P.axes).toPrestructure) := by
  have hm := Theory.elementarilyEquivalent_of_models_completeTheory concrete.toPrestructure
    M.toPrestructure hM
  obtain ⟨U,⟨g⟩⟩ := ElementaryUltrapower.exists_elementaryEmbedding M concrete
    (fun φ => (hm φ).symm)
  let e := (ElementaryEmbedding.ofIsomorphism (axisPowerIso U concreteAxes)).comp g
  letI := indexOrder e
  letI : NoMaxOrder (M.Carrier none) := imageIndex_noMax e
  have hc : CompleteSpace (hilbertImage e complete) :=
    (vectorSet_closed e complete).completeSpace_coe
  have haxes : Orthonormal ℝ (axisFamily concreteAxes) :=
    HilbertCoordinates.coordinates_orthonormal ℕ ℕ
  let P : HilbertOrderPresentation := {
    I := M.Carrier none
    H := hilbertImage e complete
    indexOrder := indexOrder e
    hilbertComplete := hc
    axes := imageAxes e complete
    orthonormal := imageAxes_orthonormal e complete (powerAxes_orthonormal U concreteAxes haxes) }
  exact ⟨P,⟨imageIso e complete⟩⟩

/-- The rational Hilbert-ball and order coordinates of an abstract model. -/
structure OrbitCoordinates (M : Structure.{0,0,0,u} language) where
  presentation : HilbertOrderPresentation.{u}
  iso : Isomorphism M.toPrestructure (standard presentation.axes).toPrestructure

/-- Choose reconstructed coordinates for a complete model of the auxiliary theory. -/
def orbitCoordinates (M : Structure.{0,0,0,u} language)
    (hM : Theory.Models theory M.toPrestructure)
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    OrbitCoordinates M :=
  let h := exists_standard_hilbert_order M hM complete
  ⟨Classical.choose h, Classical.choice (Classical.choose_spec h)⟩

/-- A tuple in the actual radius-sorted auxiliary model, read as Hilbert vectors. -/
def OrbitCoordinates.hilbertTuple {M : Structure.{0,0,0,u} language} (C : OrbitCoordinates M)
    {n : ℕ} {Γ : Fin n → ℚ≥0} (a : M.Assignment (HContext Γ)) : Fin n → C.presentation.H :=
  fun i => (C.iso (some (Γ i)) (a i) : RationalNormBall C.presentation.H (Γ i)).val

/-- Lemma on matching indexed coefficients and Gram matrices in a separated
auxiliary model with complete Hilbert balls. The conclusion quantifies
over all mixed-language auxiliary formulas on the given Hilbert ball sorts. -/
theorem model_formula_eq_of_partial_elementary_match (M : Structure.{0,0,0,u} language)
    (C : OrbitCoordinates M) {n : ℕ} (Γ : Fin n → ℚ≥0) (a b : M.Assignment (HContext Γ))
    (f : indexSupport C.presentation.axes (C.hilbertTuple a) ≃
      indexSupport C.presentation.axes (C.hilbertTuple b))
    (m : SupportMatch C.presentation.axes (C.hilbertTuple a) (C.hilbertTuple b) f)
    (φ : Formula language (HContext Γ)) :
    φ.realize M.toPrestructure a = φ.realize M.toPrestructure b := by
  have h := formula_eq_of_partial_elementary_match C.presentation.axes C.presentation.orthonormal Γ
    (C.iso.toEmbedding.mapAssignment a) (C.iso.toEmbedding.mapAssignment b) f m φ
  exact (Formula.realize_isomorphism C.iso φ a).trans
    (h.trans (Formula.realize_isomorphism C.iso φ b).symm)

/-- Banach formula equality in the actual interpreted rational Banach-ball
structure of the abstract model. The tuple data are read in the same
reconstructed Hilbert-and-order coordinates as in the auxiliary statement. -/
theorem model_banach_formula_eq_of_partial_elementary_match (M : Structure.{0,0,0,u} language)
    (hM : Theory.Models theory M.toPrestructure)
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R)))
    (C : OrbitCoordinates M) {n : ℕ} (Γ : Fin n → ℚ≥0)
    (a b : (CompletePresentation.mk M.toPrestructure hM complete).Banach.Assignment Γ)
    (f : indexSupport C.presentation.axes (C.hilbertTuple (fun i => (a i).val)) ≃
      indexSupport C.presentation.axes (C.hilbertTuple (fun i => (b i).val)))
    (m : SupportMatch C.presentation.axes
      (C.hilbertTuple (fun i => (a i).val)) (C.hilbertTuple (fun i => (b i).val)) f)
    (φ : Formula banachLanguage Γ) :
    φ.realize (CompletePresentation.mk M.toPrestructure hM complete).Banach a =
      φ.realize (CompletePresentation.mk M.toPrestructure hM complete).Banach b := by
  let P := CompletePresentation.mk M.toPrestructure hM complete
  apply Subtype.ext
  change (φ.realize P.Banach a : ℝ) = (φ.realize P.Banach b : ℝ)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨ψ,hψ⟩ := modelFormula_approximation φ (show 0 < ε / 2 by positivity)
  have ha := hψ P a
  have hb := hψ P b
  have hab := model_formula_eq_of_partial_elementary_match M C Γ
    (modelAssignment P a) (modelAssignment P b) f m ψ
  change ψ.realize P.aux (modelAssignment P a) = ψ.realize P.aux (modelAssignment P b) at hab
  rw [hab] at ha
  calc
    _ ≤ |(φ.realize P.Banach a : ℝ) - (ψ.realize P.aux (modelAssignment P b) : ℝ)| +
        |(ψ.realize P.aux (modelAssignment P b) : ℝ) - (φ.realize P.Banach b : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ ε := by
      rw [abs_sub_comm _ (φ.realize _ b : ℝ)]
      linarith

/-- The auxiliary conclusion of the orbit lemma, using the coordinates
reconstructed from the complete model. -/
theorem orbitLemma_auxiliary (M : Structure.{0,0,0,u} language)
    (hM : Theory.Models theory M.toPrestructure)
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    let C := orbitCoordinates M hM complete
    ∀ {n : ℕ} (Γ : Fin n → ℚ≥0) (a b : M.Assignment (HContext Γ))
      (f : indexSupport C.presentation.axes (C.hilbertTuple a) ≃
        indexSupport C.presentation.axes (C.hilbertTuple b)),
      SupportMatch C.presentation.axes (C.hilbertTuple a) (C.hilbertTuple b) f →
      ∀ φ : Formula language (HContext Γ),
        φ.realize M.toPrestructure a = φ.realize M.toPrestructure b :=
  model_formula_eq_of_partial_elementary_match M (orbitCoordinates M hM complete)

/-- The pure Banach conclusion of the orbit lemma on the model's actual
interpreted rational Banach-ball sorts. -/
theorem orbitLemma_banach (M : Structure.{0,0,0,u} language)
    (hM : Theory.Models theory M.toPrestructure)
    (complete : ∀ R, CompleteSpace (M.toPrestructure.Carrier (some R))) :
    let P := CompletePresentation.mk M.toPrestructure hM complete
    let C := orbitCoordinates M hM complete
    ∀ {n : ℕ} (Γ : Fin n → ℚ≥0) (a b : P.Banach.Assignment Γ)
      (f : indexSupport C.presentation.axes (C.hilbertTuple (modelAssignment P a)) ≃
        indexSupport C.presentation.axes (C.hilbertTuple (modelAssignment P b))),
      SupportMatch C.presentation.axes
        (C.hilbertTuple (modelAssignment P a)) (C.hilbertTuple (modelAssignment P b)) f →
      ∀ φ : Formula banachLanguage Γ, φ.realize P.Banach a = φ.realize P.Banach b :=
  model_banach_formula_eq_of_partial_elementary_match M hM complete (orbitCoordinates M hM complete)

end
end YTheoryNIP.AuxiliaryLanguage
