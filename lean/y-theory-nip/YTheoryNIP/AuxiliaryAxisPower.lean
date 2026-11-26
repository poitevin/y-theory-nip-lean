import YTheoryNIP.AuxiliaryAxisOrbit
import YTheoryNIP.AuxiliaryBanachUltraproduct
import YTheoryNIP.OmittedColumnPower
import YTheoryNIP.BanachBallPower

/-! The auxiliary ultrapower on the order germs and the analytic Hilbert ultrapower. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples Filter Set
open NormFormula NormFormula.BanachUltrapower OmittedColumnPower StepOne
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

universe u v

variable {Ω : Type v} {I H : Type u} (U : Ultrafilter Ω)
  [LinearOrder I] [Nonempty I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private instance germNonempty (U : Ultrafilter Ω) [Nonempty I] : Nonempty (GermOf U I) :=
  ⟨((fun _ : Ω => Classical.choice ‹Nonempty I›) : Ω → I)⟩

omit [LinearOrder I] [Nonempty I] [InnerProductSpace ℝ H] in
private theorem axisBall_le (v : I → RationalNormBall H 1) (i : I) : ‖(v i).val‖ ≤ 1 := by
  simpa using (v i).property

private def ballGerm (v : I → RationalNormBall H 1) (i : GermOf U I) :
    RationalNormBall (BanachUltrapower U H) 1 :=
  ⟨germVector U (fun j => (v j).val) (axisBall_le v) i, by
    induction i using Germ.inductionOn with
    | _ a =>
      rw [germVector_rep]
      exact norm_ofBounded_le U _ (.of_forall fun w => (v (a w)).property)⟩

/-- Row and column vectors obtained from representatives over the same ultrafilter. -/
def powerAxes (A : Axes I H) : Axes (GermOf U I) (BanachUltrapower U H) where
  E := ballGerm U A.E
  F := ballGerm U A.F

private abbrev factors (A : Axes I H) :=
  fun _ : Ω => (standard A).toPrestructure

private abbrev raw (A : Axes I H) := ReducedProduct.rawPrestructure U (factors A)
private abbrev analytic (A : Axes I H) := (standard (powerAxes U A)).toPrestructure

private def rawMap (A : Axes I H) (s : AuxSort) :
    (raw U A).Carrier s → (analytic U A).Carrier s :=
  match s with
  | none => fun a => (Germ.ofFun (a : Ω → I) : GermOf U I)
  | some r => fun a => BanachBallPower.ballPowerIso U H r (BanachBallPower.ballClass U H r a)

private theorem rawMap_isometry (A : Axes I H) (s : AuxSort) :
    Isometry (rawMap U A s) := by
  apply Isometry.of_dist_eq
  intro a b
  cases s with
  | none =>
    have ht := NNReal.continuous_coe.continuousAt.tendsto.comp
      (ReducedProduct.tendsto_coordinateNNDist U (factors A) none a b)
    change Tendsto (fun w => dist (a w) (b w)) U (𝓝 (dist a b)) at ht
    apply tendsto_nhds_unique _ ht
    apply tendsto_const_nhds.congr'
    let i : Ω → I := a
    let j : Ω → I := b
    by_cases h : (i : GermOf U I) = (j : GermOf U I)
    · filter_upwards [Germ.coe_eq.mp h] with w hw
      rw [standard_index_dist (powerAxes U A), standard_index_dist A]
      exact (if_pos h).trans (if_pos hw).symm
    · filter_upwards [U.eventually_not.mpr (h ∘ Germ.coe_eq.mpr)] with w hw
      rw [standard_index_dist (powerAxes U A), standard_index_dist A]
      exact (if_neg h).trans (if_neg hw).symm
  | some r =>
    change dist (BanachBallPower.ballPowerIso U H r (BanachBallPower.ballClass U H r a))
      (BanachBallPower.ballPowerIso U H r (BanachBallPower.ballClass U H r b)) = dist a b
    rw [(BanachBallPower.ballPowerIso U H).toEmbedding.isometry r |>.dist_eq]
    exact ((ReducedProduct.rawPrestructure U (fun _ => BanachBallPower.banachPre H)).toCompletedCarrier_isometry r).dist_eq a b

private def rawEmbedding (A : Axes I H) : Embedding (raw U A) (analytic U A) where
  toFun := rawMap U A
  isometry := rawMap_isometry U A
  map_function := by
    intro n Γ r f a
    cases f with
    | hilbert f =>
      let M := ReducedProduct.rawPrestructure U (fun _ => BanachBallPower.banachPre H)
      have h := (BanachBallPower.ballPowerIso U H).toEmbedding.map_function f
        (M.completionEmbedding.mapAssignment a)
      have hf := congrArg ((BanachBallPower.ballPowerIso U H) _) (M.completionEmbedding.map_function f a)
      exact hf.trans h
    | row =>
      apply Subtype.ext
      exact BanachBallPower.ballToBanach_ballClass U H 1 _
    | col =>
      apply Subtype.ext
      exact BanachBallPower.ballToBanach_ballClass U H 1 _
  map_predicate := by
    intro n Γ p a
    cases p
    let i : Ω → I := a 0
    let j : Ω → I := a 1
    let v (w : Ω) := (standard A).predicateInterpretation Predicate.lt (fun k => a k w)
    change TruthValue.ultralimit U v =
      (standard (powerAxes U A)).predicateInterpretation Predicate.lt (fun k => rawMap U A none (a k))
    apply tendsto_nhds_unique (Ultralimit.tendsto_along U v)
    apply tendsto_const_nhds.congr'
    by_cases h : (i : GermOf U I) < (j : GermOf U I)
    · filter_upwards [(germ_lt_iff U i j).mp h] with w hw
      rw [standard_lt, show v w = _ from standard_lt A _]
      exact (if_pos h).trans (if_pos hw).symm
    · filter_upwards [U.eventually_not.mpr (h ∘ (germ_lt_iff U i j).mpr)] with w hw
      rw [standard_lt, show v w = _ from standard_lt A _]
      exact (if_neg h).trans (if_neg hw).symm

private theorem dense_rawEmbedding (A : Axes I H) (s : AuxSort) :
    DenseRange (rawEmbedding U A s) := by
  cases s with
  | none => exact Function.Surjective.denseRange fun i =>
      Germ.inductionOn i fun a => ⟨a,rfl⟩
  | some r =>
    exact ((BanachBallPower.ballPowerIso U H).bijective r).surjective.denseRange.comp
      ((ReducedProduct.rawPrestructure U (fun _ => BanachBallPower.banachPre H)).denseRange_toCompletedCarrier r)
      ((BanachBallPower.ballPowerIso U H).toEmbedding.isometry r).continuous

private theorem complete_analytic (A : Axes I H) (s : AuxSort) :
    CompleteSpace ((analytic U A).Carrier s) := by
  cases s with
  | none =>
    letI : MetricSpace (GermOf U I) := discreteMetric _
    change CompleteSpace (GermOf U I)
    apply Metric.complete_of_cauchySeq_tendsto
    intro x hx
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hx 1 zero_lt_one
    refine ⟨x n, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n,fun m hm => ?_⟩)⟩
    have hh := hn n le_rfl m hm
    change dist (x n) (x m) < 1 at hh
    rw [show dist (x n) (x m) = _ from standard_index_dist (powerAxes U A) (x n) (x m)] at hh
    split_ifs at hh with h
    · exact h
    · exact (lt_irrefl _ hh).elim
  | some r =>
    change CompleteSpace (RationalNormBall (BanachUltrapower U H) r)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe

/-- The completed logical ultrapower uses exactly the order germs and the
closed rational balls of the analytic Hilbert ultrapower, with both named axes. -/
def axisPowerIso (A : Axes I H) :
    Isomorphism (ReducedProduct.completedReducedProduct U
      (fun _ : Ω => (standard A).toPrestructure)).toPrestructure
      (standard (powerAxes U A)).toPrestructure := by
  let g := rawEmbedding U A
  let i := completionIsoComplete (standard (powerAxes U A)) (complete_analytic U A)
  refine i.symm.comp { toEmbedding := g.completion, bijective := ?_ }
  intro s
  refine ⟨(g.completionMapCarrier_isometry s).injective,?_⟩
  have hc := (g.completionMapCarrier_isometry s).isUniformInducing.isComplete_range.isClosed
  have hd := ((analytic U A).denseRange_toCompletedCarrier s).comp
    (dense_rawEmbedding U A s) ((analytic U A).toCompletedCarrier_isometry s).continuous
  intro z
  apply (show closure (range (g.completionMapCarrier s)) ⊆ _
    from hc.closure_subset_iff.mpr subset_rfl)
  apply closure_mono _ (hd z)
  rintro _ ⟨x,rfl⟩
  exact ⟨(raw U A).toCompletedCarrier s x,g.completionMapCarrier_toCompletedCarrier s x⟩

private theorem axisPowerIso_rep (A : Axes I H) (s : AuxSort) (x : (raw U A).Carrier s) :
    axisPowerIso U A s ((raw U A).toCompletedCarrier s x) = rawMap U A s x := by
  let g := rawEmbedding U A
  let i := completionIsoComplete (standard (powerAxes U A)) (complete_analytic U A)
  change (i.toEquiv s).symm (g.completionMapCarrier s ((raw U A).toCompletedCarrier s x)) = _
  rw [g.completionMapCarrier_toCompletedCarrier]
  exact (i.toEquiv s).symm_apply_apply (g s x)

/-- A representative of the logical index sort is sent to its germ. -/
theorem axisPowerIso_index_rep (A : Axes I H) (a : Ω → I) :
    axisPowerIso U A none
        ((ReducedProduct.rawPrestructure U (fun _ : Ω => (standard A).toPrestructure))
          |>.toCompletedCarrier none a) = (a : GermOf U I) :=
  axisPowerIso_rep U A none a

/-- A representative of a logical Hilbert ball is sent to the same
bounded family in the analytic Hilbert ultrapower. -/
theorem axisPowerIso_ball_rep (A : Axes I H) (r : ℚ≥0) (a : Ω → RationalNormBall H r) :
    (axisPowerIso U A (some r)
        ((ReducedProduct.rawPrestructure U (fun _ : Ω => (standard A).toPrestructure))
          |>.toCompletedCarrier (some r) a) :
      RationalNormBall (BanachUltrapower U H) r).val =
        ofBounded U (BanachBallPower.banachFamily U H r a) :=
  (congrArg Subtype.val (axisPowerIso_rep U A (some r) a)).trans
    (BanachBallPower.ballToBanach_ballClass U H r a)

/-- The mixed-language diagonal embedding is elementary by Łoś. -/
def axisDiagonalElementary (A : Axes I H) :
    ElementaryEmbedding (standard A).toPrestructure (standard (powerAxes U A)).toPrestructure :=
  (ElementaryEmbedding.ofIsomorphism (axisPowerIso U A)).comp
    (ReducedProduct.diagonalCompletedElementaryEmbedding U (standard A).toPrestructure)

@[simp] theorem axisDiagonalElementary_index (A : Axes I H) (i : I) :
    axisDiagonalElementary U A none i = ((fun _ : Ω => i) : GermOf U I) :=
  axisPowerIso_index_rep U A (fun _ => i)

@[simp] theorem axisDiagonalElementary_ball (A : Axes I H) (r : ℚ≥0)
    (x : RationalNormBall H r) :
    (axisDiagonalElementary U A (some r) x : RationalNormBall (BanachUltrapower U H) r).val =
      UltrapowerMaps.diagonal U x.val := by
  exact (axisPowerIso_ball_rep U A r (fun _ => x)).trans
    (ofBounded_eq_of_eventuallyEq U (.of_forall fun _ => rfl))

omit [LinearOrder I] [Nonempty I] in
private theorem inner_ballGerm_limit (v z : I → RationalNormBall H 1) (i j : Ω → I) :
    Tendsto (fun w => ⟪(v (i w)).val,(z (j w)).val⟫) U
      (𝓝 ⟪(ballGerm U v (i : GermOf U I)).val,(ballGerm U z (j : GermOf U I)).val⟫) :=
  tendsto_inner_ofBounded U _ _

omit [Nonempty I] in
private theorem inner_ballGerm_same (v : I → RationalNormBall H 1)
    (hv : Orthonormal ℝ (fun i => (v i).val)) (i j : GermOf U I) :
    ⟪(ballGerm U v i).val,(ballGerm U v j).val⟫ = if i = j then 1 else 0 := by
  induction i, j using Germ.inductionOn₂ with
  | _ i j =>
    apply tendsto_nhds_unique (inner_ballGerm_limit U v v i j)
    apply tendsto_const_nhds.congr'
    by_cases h : (i : GermOf U I) = (j : GermOf U I)
    · filter_upwards [Germ.coe_eq.mp h] with w hw
      change (if (i : GermOf U I) = (j : GermOf U I) then (1 : ℝ) else 0) =
        ⟪(v (i w)).val,(v (j w)).val⟫
      rw [if_pos h, orthonormal_iff_ite.mp hv, if_pos hw]
    · filter_upwards [U.eventually_not.mpr (h ∘ Germ.coe_eq.mpr)] with w hw
      change (if (i : GermOf U I) = (j : GermOf U I) then (1 : ℝ) else 0) =
        ⟪(v (i w)).val,(v (j w)).val⟫
      rw [if_neg h, orthonormal_iff_ite.mp hv, if_neg hw]

omit [LinearOrder I] [Nonempty I] in
private theorem inner_ballGerm_mixed (v z : I → RationalNormBall H 1)
    (hvz : ∀ i j, ⟪(v i).val,(z j).val⟫ = 0) (i j : GermOf U I) :
    ⟪(ballGerm U v i).val,(ballGerm U z j).val⟫ = 0 := by
  induction i, j using Germ.inductionOn₂ with
  | _ i j =>
    exact tendsto_nhds_unique (inner_ballGerm_limit U v z i j)
      (tendsto_const_nhds.congr' (.of_forall fun w => (hvz (i w) (j w)).symm))

omit [Nonempty I] in
/-- The named row and column axes remain jointly orthonormal. -/
theorem powerAxes_orthonormal (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A)) :
    Orthonormal ℝ (axisFamily (powerAxes U A)) := by
  classical
  have h := orthonormal_iff_ite.mp hA
  have hE : Orthonormal ℝ (fun i => (A.E i).val) := hA.comp Sum.inl Sum.inl_injective
  have hF : Orthonormal ℝ (fun i => (A.F i).val) := hA.comp Sum.inr Sum.inr_injective
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [axisFamily, Sum.elim_inl, Sum.inl.injEq] using inner_ballGerm_same U A.E hE i j
  · simpa only [axisFamily, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false] using
      inner_ballGerm_mixed U A.E A.F (fun i j => by simpa [axisFamily] using h (.inl i) (.inr j)) i j
  · simpa only [axisFamily, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false] using
      inner_ballGerm_mixed U A.F A.E (fun i j => by simpa [axisFamily] using h (.inr i) (.inl j)) i j
  · simpa only [axisFamily, Sum.elim_inr, Sum.inr.injEq] using inner_ballGerm_same U A.F hF i j

/-- The constant index germ. -/
def diagonalIndex (i : I) : GermOf U I := ((fun _ : Ω => i) : Ω → I)

omit [LinearOrder I] [Nonempty I] in
private theorem diagonal_axis (A : Axes I H) (i : I ⊕ I) :
    axisFamily (powerAxes U A) ((Sum.map (diagonalIndex U) (diagonalIndex U)) i) =
      UltrapowerMaps.diagonal U (axisFamily A i) := by
  cases i with
  | inl i => exact (diagonal_eq_germVector U (fun j => (A.E j).val) (axisBall_le A.E) i).symm
  | inr i => exact (diagonal_eq_germVector U (fun j => (A.F j).val) (axisBall_le A.F) i).symm

omit [LinearOrder I] [Nonempty I] in
private theorem inner_diagonal_limit (v : I → RationalNormBall H 1) (i : Ω → I) (x : H) :
    Tendsto (fun w => ⟪(v (i w)).val,x⟫) U
      (𝓝 ⟪(ballGerm U v (i : GermOf U I)).val,UltrapowerMaps.diagonal U x⟫) :=
  tendsto_inner_ofBounded U _ _

omit [LinearOrder I] [Nonempty I] in
/-- Every nonzero coefficient of a diagonal vector in the enlarged axis
family is at a diagonal axis, and its coefficient retains its original value. -/
theorem exists_diagonal_of_nonzero_power_coefficient (A : Axes I H)
    (hA : Orthonormal ℝ (axisFamily A)) (x : H) (i : GermOf U I ⊕ GermOf U I)
    (hi : ⟪axisFamily (powerAxes U A) i,UltrapowerMaps.diagonal U x⟫ ≠ 0) :
    ∃ j : I ⊕ I, i = Sum.map (diagonalIndex U) (diagonalIndex U) j ∧
      ⟪axisFamily (powerAxes U A) i,UltrapowerMaps.diagonal U x⟫ = ⟪axisFamily A j,x⟫ := by
  rcases i with i | i
  · induction i using Germ.inductionOn with
    | _ i =>
      have ht := inner_diagonal_limit U A.E i x
      obtain ⟨j,hj,hc⟩ := eventually_constant_of_nonzero_axis_limit U A hA x
        (fun w => Sum.inl (i w)) ht hi
      cases j with
      | inl j => exact ⟨.inl j, congrArg Sum.inl (Germ.coe_eq.mpr (hj.mono fun _ h => Sum.inl.inj h)),hc.symm⟩
      | inr j =>
        obtain ⟨_, hh⟩ := hj.exists
        cases hh
  · induction i using Germ.inductionOn with
    | _ i =>
      have ht := inner_diagonal_limit U A.F i x
      obtain ⟨j,hj,hc⟩ := eventually_constant_of_nonzero_axis_limit U A hA x
        (fun w => Sum.inr (i w)) ht hi
      cases j with
      | inl j =>
        obtain ⟨_, hh⟩ := hj.exists
        cases hh
      | inr j => exact ⟨.inr j, congrArg Sum.inr (Germ.coe_eq.mpr (hj.mono fun _ h => Sum.inr.inj h)),hc.symm⟩

omit [LinearOrder I] [Nonempty I] in
/-- Coefficients at diagonal axes are unchanged in the analytic power. -/
theorem power_coefficient_diagonal (A : Axes I H) (x : H) (i : I ⊕ I) :
    ⟪axisFamily (powerAxes U A) (Sum.map (diagonalIndex U) (diagonalIndex U) i),
      UltrapowerMaps.diagonal U x⟫ = ⟪axisFamily A i,x⟫ := by
  rw [diagonal_axis]
  let D : H →ₗᵢ[ℝ] BanachUltrapower U H := UltrapowerMaps.diagonalIsometry U
  exact D.inner_map_map _ _

/-- The union of the row and column supports across a tuple. -/
def indexSupport (A : Axes I H) {n : ℕ} (a : Fin n → H) : Set I :=
  {i | ∃ r, ⟪(A.E i).val,a r⟫ ≠ 0 ∨ ⟪(A.F i).val,a r⟫ ≠ 0}

omit [LinearOrder I] [Nonempty I] in
/-- The union of the nonzero index supports of a finite Hilbert tuple is countable. -/
theorem indexSupport_countable (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    {n : ℕ} (a : Fin n → H) :
    (indexSupport A a).Countable := by
  have hc (r : Fin n) : (Function.support (fun i : I ⊕ I => ⟪axisFamily A i,a r⟫)).Countable := by
    have hs : Summable (fun i : I ⊕ I => ⟪axisFamily A i,a r⟫ ^ 2) := by
      simpa [Real.norm_eq_abs,sq_abs] using hA.inner_products_summable (a r)
    exact hs.countable_support.mono (fun _ hi => pow_ne_zero 2 hi)
  apply (Set.countable_iUnion fun r => (hc r).image (Sum.elim id id)).mono
  rintro i ⟨r,he | hf⟩
  · exact Set.mem_iUnion.mpr ⟨r,Sum.inl i,he,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨r,Sum.inr i,hf,rfl⟩

omit [LinearOrder I] [Nonempty I] in
/-- On an entire finite tuple the new index support is exactly the
image of the old one under the diagonal index embedding. -/
theorem indexSupport_diagonal (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A))
    {n : ℕ} (a : Fin n → H) :
    indexSupport (powerAxes U A) (fun r => UltrapowerMaps.diagonal U (a r)) =
      diagonalIndex U '' indexSupport A a := by
  ext i
  constructor
  · rintro ⟨r,hE | hF⟩
    · obtain ⟨j,hj,hc⟩ := exists_diagonal_of_nonzero_power_coefficient U A hA (a r) (.inl i) hE
      cases j with
      | inl j => exact ⟨j,⟨r,Or.inl (hc ▸ hE)⟩, (Sum.inl.inj hj).symm⟩
      | inr j => cases hj
    · obtain ⟨j,hj,hc⟩ := exists_diagonal_of_nonzero_power_coefficient U A hA (a r) (.inr i) hF
      cases j with
      | inl j => cases hj
      | inr j => exact ⟨j,⟨r,Or.inr (hc ▸ hF)⟩, (Sum.inr.inj hj).symm⟩
  · rintro ⟨j,⟨r,hE | hF⟩,rfl⟩
    · have h := power_coefficient_diagonal U A (a r) (.inl j)
      exact ⟨r,Or.inl (h.symm ▸ hE)⟩
    · have h := power_coefficient_diagonal U A (a r) (.inr j)
      exact ⟨r,Or.inr (h.symm ▸ hF)⟩

omit [LinearOrder I] [Nonempty I] in
private theorem coefficient_mem_support (A : Axes I H) {n : ℕ} (a : Fin n → H)
    (r : Fin n) (i : I ⊕ I) (h : ⟪axisFamily A i,a r⟫ ≠ 0) :
    i.elim id id ∈ indexSupport A a := by
  cases i with
  | inl i => exact ⟨r,Or.inl h⟩
  | inr i => exact ⟨r,Or.inr h⟩

set_option maxHeartbeats 1000000 in
/-- Conditional orbit theorem on standard presentations. The order
automorphism is needed only in the order ultrapower, and it need only agree
with the supplied support bijection on diagonal points. -/
theorem formula_eq_of_power_relabel (A : Axes I H)
    (hA : Orthonormal ℝ (axisFamily A)) {n : ℕ} (Γ : Fin n → ℚ≥0)
    (a b : (standard A).Assignment (HContext Γ))
    (f : indexSupport A (fun r => (a r : RationalNormBall H (Γ r)).val) ≃
      indexSupport A (fun r => (b r : RationalNormBall H (Γ r)).val))
    (σ : GermOf U I ≃o GermOf U I)
    (hσ : ∀ i, σ (diagonalIndex U i.val) = diagonalIndex U (f i).val)
    (hE : ∀ r i, ⟪(A.E i.val).val,(a r : RationalNormBall H (Γ r)).val⟫ =
      ⟪(A.E (f i).val).val,(b r : RationalNormBall H (Γ r)).val⟫)
    (hF : ∀ r i, ⟪(A.F i.val).val,(a r : RationalNormBall H (Γ r)).val⟫ =
      ⟪(A.F (f i).val).val,(b r : RationalNormBall H (Γ r)).val⟫)
    (hgram : ∀ r s, ⟪(a r : RationalNormBall H (Γ r)).val,(a s : RationalNormBall H (Γ s)).val⟫ =
      ⟪(b r : RationalNormBall H (Γ r)).val,(b s : RationalNormBall H (Γ s)).val⟫)
    (φ : Formula language (HContext Γ)) :
    φ.realize (standard A).toPrestructure a = φ.realize (standard A).toPrestructure b := by
  let E := axisDiagonalElementary U A
  let A' := powerAxes U A
  let a' (r : Fin n) : H := (a r : RationalNormBall H (Γ r)).val
  let b' (r : Fin n) : H := (b r : RationalNormBall H (Γ r)).val
  let d : I ⊕ I → GermOf U I ⊕ GermOf U I := Sum.map (diagonalIndex U) (diagonalIndex U)
  let D : H →ₗᵢ[ℝ] BanachUltrapower U H := UltrapowerMaps.diagonalIsometry U
  let e := Equiv.sumCongr σ.toEquiv σ.toEquiv
  have relabel (r : Fin n) (i : GermOf U I ⊕ GermOf U I) :
      ⟪axisFamily A' i,UltrapowerMaps.diagonal U (a' r)⟫ =
      ⟪axisFamily A' (e i),UltrapowerMaps.diagonal U (b' r)⟫ := by
    by_cases hl : ⟪axisFamily A' i,UltrapowerMaps.diagonal U (a' r)⟫ = 0
    · by_cases hr : ⟪axisFamily A' (e i),UltrapowerMaps.diagonal U (b' r)⟫ = 0
      · exact hl.trans hr.symm
      · exfalso
        obtain ⟨j,hj,hc⟩ := exists_diagonal_of_nonzero_power_coefficient U A hA (b' r) (e i) hr
        have hmem := coefficient_mem_support A b' r j (hc ▸ hr)
        cases j with
        | inl j =>
          let k := f.symm ⟨j,hmem⟩
          have hk : (f k).val = j := congrArg Subtype.val (f.apply_symm_apply ⟨j,hmem⟩)
          have he : i = d (.inl k.val) := e.injective (by rw [hj]; change _ = Sum.inl (σ (diagonalIndex U k.val)); rw [hσ k,hk]; rfl)
          rw [he,power_coefficient_diagonal] at hl
          apply hr
          rw [hc]
          exact (by simpa only [axisFamily,Sum.elim_inl,hk] using (hE r k).symm.trans hl)
        | inr j =>
          let k := f.symm ⟨j,hmem⟩
          have hk : (f k).val = j := congrArg Subtype.val (f.apply_symm_apply ⟨j,hmem⟩)
          have he : i = d (.inr k.val) := e.injective (by rw [hj]; change _ = Sum.inr (σ (diagonalIndex U k.val)); rw [hσ k,hk]; rfl)
          rw [he,power_coefficient_diagonal] at hl
          apply hr
          rw [hc]
          exact (by simpa only [axisFamily,Sum.elim_inr,hk] using (hF r k).symm.trans hl)
    · obtain ⟨j,hj,hc⟩ := exists_diagonal_of_nonzero_power_coefficient U A hA (a' r) i hl
      have hmem := coefficient_mem_support A a' r j (hc ▸ hl)
      cases j with
      | inl j =>
        rw [hc,hj]
        have he : e (d (.inl j)) = d (.inl (f ⟨j,hmem⟩).val) := congrArg Sum.inl (hσ ⟨j,hmem⟩)
        rw [he,power_coefficient_diagonal]
        exact hE r ⟨j,hmem⟩
      | inr j =>
        rw [hc,hj]
        have he : e (d (.inr j)) = d (.inr (f ⟨j,hmem⟩).val) := congrArg Sum.inr (hσ ⟨j,hmem⟩)
        rw [he,power_coefficient_diagonal]
        exact hF r ⟨j,hmem⟩
  have map_val (c : (standard A).Assignment (HContext Γ)) (r : Fin n) :
      (E.toEmbedding.mapAssignment c r : RationalNormBall (BanachUltrapower U H) (Γ r)).val =
        UltrapowerMaps.diagonal U (c r : RationalNormBall H (Γ r)).val :=
    axisDiagonalElementary_ball U A (Γ r) (c r)
  have gram (x y : H) :
      ⟪UltrapowerMaps.diagonal U x,UltrapowerMaps.diagonal U y⟫ = ⟪x,y⟫ :=
    D.inner_map_map x y
  have hp := formula_eq_of_global_relabel A' (powerAxes_orthonormal U A hA) σ Γ
    (E.toEmbedding.mapAssignment a) (E.toEmbedding.mapAssignment b)
    (fun r i => by rw [map_val,map_val]; exact relabel r i)
    (fun r s => by
      simp only [map_val,gram]
      exact hgram r s) φ
  exact (E.isElementary φ a).trans (hp.trans (E.isElementary φ b).symm)

/-- The conditional orbit theorem transfers to all formulas on the
interpreted rational Banach balls. -/
theorem banach_formula_eq_of_power_relabel (A : Axes I H)
    (hA : Orthonormal ℝ (axisFamily A)) {n : ℕ} (Γ : Fin n → ℚ≥0)
    (a b : (banachStructure A).Assignment Γ)
    (f : indexSupport A (fun r => (a r : RationalNormBall (Interpreted A) (Γ r)).val.val) ≃
      indexSupport A (fun r => (b r : RationalNormBall (Interpreted A) (Γ r)).val.val))
    (σ : GermOf U I ≃o GermOf U I)
    (hσ : ∀ i, σ (diagonalIndex U i.val) = diagonalIndex U (f i).val)
    (hE : ∀ r i, ⟪(A.E i.val).val,(a r : RationalNormBall (Interpreted A) (Γ r)).val.val⟫ =
      ⟪(A.E (f i).val).val,(b r : RationalNormBall (Interpreted A) (Γ r)).val.val⟫)
    (hF : ∀ r i, ⟪(A.F i.val).val,(a r : RationalNormBall (Interpreted A) (Γ r)).val.val⟫ =
      ⟪(A.F (f i).val).val,(b r : RationalNormBall (Interpreted A) (Γ r)).val.val⟫)
    (hgram : ∀ r s, ⟪(a r : RationalNormBall (Interpreted A) (Γ r)).val.val,
      (a s : RationalNormBall (Interpreted A) (Γ s)).val.val⟫ =
      ⟪(b r : RationalNormBall (Interpreted A) (Γ r)).val.val,
      (b s : RationalNormBall (Interpreted A) (Γ s)).val.val⟫)
    (φ : Formula banachLanguage Γ) :
    φ.realize (banachStructure A).toPrestructure a =
      φ.realize (banachStructure A).toPrestructure b := by
  apply Subtype.ext
  change (φ.realize (banachStructure A).toPrestructure a : ℝ) =
    (φ.realize (banachStructure A).toPrestructure b : ℝ)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨ψ,hψ⟩ := formula_approximation φ (show 0 < ε / 2 by positivity)
  let P : StandardPresentation := ⟨I,H,A⟩
  have ha := hψ P a
  have hb := hψ P b
  have hab := formula_eq_of_power_relabel U A hA Γ
    (banachAssignment A a) (banachAssignment A b) f σ hσ hE hF hgram ψ
  change |(φ.realize (banachStructure A).toPrestructure a : ℝ) -
    (ψ.realize (standard A).toPrestructure (banachAssignment A a) : ℝ)| < ε / 2 at ha
  change |(φ.realize (banachStructure A).toPrestructure b : ℝ) -
    (ψ.realize (standard A).toPrestructure (banachAssignment A b) : ℝ)| < ε / 2 at hb
  rw [hab] at ha
  calc
    _ ≤ |(φ.realize (banachStructure A).toPrestructure a : ℝ) -
          (ψ.realize (standard A).toPrestructure (banachAssignment A b) : ℝ)| +
        |(ψ.realize (standard A).toPrestructure (banachAssignment A b) : ℝ) -
          (φ.realize (banachStructure A).toPrestructure b : ℝ)| := abs_sub_le _ _ _
    _ ≤ ε := by
      rw [abs_sub_comm _ (φ.realize _ b : ℝ)]
      linarith

end
end YTheoryNIP.AuxiliaryLanguage
