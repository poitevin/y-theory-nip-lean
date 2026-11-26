import YTheoryNIP.CoordinatePositions
import YTheoryNIP.BallBackAndForth

/-! Finite coordinate positions give dense back-and-forth in the rational balls. -/

namespace YTheoryNIP.PowerBackAndForth

open NormFormula NormFormula.BanachUltrapower Filter
open OmittedColumnPower CoordinatePowerRelabel OrderPowerRelabel OrderPowerTypes
open FinitePowerCoordinates CoordinatePositions UltrapowerMaps
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal ENNReal Topology

noncomputable section

set_option maxHeartbeats 250000

variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J]
  (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] (U : Ultrafilter ℕ)

local notation "G" => GermOf U

abbrev Carrier (S : Type*) [LinearOrder S] [OrderBot S] :=
  BanachUltrapower U (OmittedColumn.BanachSum S K)

local notation "B" => Carrier K U

def projection (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    B S →ₗ[ℝ] Power (I := S) U :=
  (WithLp.fstL 2 ℝ _ _).toLinearMap.comp (AddHilbertSummand.picture (I := S) U K).toLinearMap

/-- The subspace whose Hilbert coordinate support is contained in the designated set. -/
def subspace (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S]
    (s : Set (G S)) : Submodule ℝ (B S) :=
  (supported U s).comap (projection K U S)

theorem subspace_mono {S : Type*} [LinearOrder S] [OrderBot S] [NoMaxOrder S]
    {s t : Set (G S)} (h : s ⊆ t) : subspace K U S s ≤ subspace K U S t := by
  unfold subspace
  apply Submodule.comap_mono
  exact supported_mono U h

def pictureContinuous (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    B S ≃L[ℝ] WithLp 2 (Power (I := S) U × BanachUltrapower U K) :=
  (mapEquiv U (OmittedColumn.hilbertEquiv S K)).trans (splitIso U).toContinuousLinearEquiv

theorem subspace_dense (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] :
    Dense (subspace K U S Set.univ : Set (B S)) := by
  have hd : Dense ((supported (S := S) U Set.univ : Set (Power (I := S) U)) ×ˢ
      (Set.univ : Set (BanachUltrapower U K))) :=
    (algebraic_dense (I := S) U).prod dense_univ
  let E := (pictureContinuous K U S).toHomeomorph.trans (WithLp.homeomorphProd 2 _ _)
  have hE : E ⁻¹' ((supported (S := S) U Set.univ : Set (Power (I := S) U)) ×ˢ
      (Set.univ : Set (BanachUltrapower U K))) = (subspace K U S Set.univ : Set (B S)) := by
    ext x
    change ((AddHilbertSummand.picture (I := S) U K x).fst ∈ supported U Set.univ ∧ True) ↔
      (AddHilbertSummand.picture (I := S) U K x).fst ∈ supported U Set.univ
    exact ⟨And.left, fun h => ⟨h,trivial⟩⟩
  rw [← hE]
  exact E.isOpenQuotientMap.dense_preimage_iff.mpr hd

variable (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U)

local notation "Pos" => Position (I := I) (J := J) U

private def rearrange (s : Pos) :=
  (transport U s.labels s.bot_eq d).withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (BanachUltrapower U K))

/-- The Hilbert-coordinate relabeling on the full linear carriers. -/
def relabel (s : Pos) : B I ≃ₗ[ℝ] B J :=
  (AddHilbertSummand.picture (I := I) U K).trans
    ((rearrange K U d s).toLinearEquiv.trans (AddHilbertSummand.picture (I := J) U K).symm)

theorem relabel_norm (hU : (U : Filter ℕ) ≤ atTop) (s : Pos) {x : B I}
    (hx : x ∈ subspace K U I (Set.range s.left)) :
    ‖relabel K U d s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let E := AddHilbertSummand.picture (I := I) U K
  let F := AddHilbertSummand.picture (I := J) U K
  let T := rearrange K U d s
  change ‖F.symm (T (E x))‖ ^ 2 = ‖x‖ ^ 2
  rw [AddHilbertSummand.picture_norm_sq U (F.symm (T (E x))), F.apply_symm_apply,
    T.norm_map, AddHilbertSummand.picture_norm_sq U x]
  change ‖E x‖^2 + qPower U (transport U s.labels s.bot_eq d (E x).fst)^2 =
    ‖E x‖^2 + qPower U (E x).fst^2
  have hx' : (E x).fst ∈ supported U (Set.range s.left) := hx
  rw [transport_q U hU _ _ d s.left s.same hx']

theorem relabel_eq_if_extends {s t : Pos} (h : s.Extends t) {x : B I}
    (hx : x ∈ subspace K U I (Set.range s.left)) :
    relabel K U d s x = relabel K U d t x := by
  apply (AddHilbertSummand.picture (I := J) U K).injective
  change (AddHilbertSummand.picture (I := J) U K)
    ((AddHilbertSummand.picture (I := J) U K).symm
      (rearrange K U d s (AddHilbertSummand.picture (I := I) U K x))) =
    (AddHilbertSummand.picture (I := J) U K)
    ((AddHilbertSummand.picture (I := J) U K).symm
      (rearrange K U d t (AddHilbertSummand.picture (I := I) U K x)))
  simp only [LinearEquiv.apply_symm_apply]
  let z := AddHilbertSummand.picture (I := I) U K x
  change WithLp.toLp 2 (transport U s.labels s.bot_eq d z.fst,z.snd) =
    WithLp.toLp 2 (transport U t.labels t.bot_eq d z.fst,z.snd)
  have hx' : z.fst ∈ supported U (Set.range s.left) := hx
  rw [transport_eq_on U _ _ _ _ d _ h.2 hx']

theorem relabel_symm_mem (s : Pos) {y : B J}
    (hy : y ∈ subspace K U J (s.labels '' Set.range s.left)) :
    (relabel K U d s).symm y ∈ subspace K U I (Set.range s.left) := by
  let E := AddHilbertSummand.picture (I := I) U K
  let F := AddHilbertSummand.picture (I := J) U K
  let T := rearrange K U d s
  change (E (E.symm (T.symm (F y)))).fst ∈ supported U (Set.range s.left)
  rw [E.apply_symm_apply]
  change (transport U s.labels s.bot_eq d).symm (F y).fst ∈ _
  rw [transport_symm_apply]
  have hy' : (F y).fst ∈ supported U (s.labels '' Set.range s.left) := hy
  have hh := transport_supported U s.labels.symm (s.labels.symm_apply_eq.mpr s.bot_eq.symm)
    d.symm _ hy'
  rw [Set.image_image] at hh
  simpa only [Equiv.symm_apply_apply, Set.image_id'] using hh

theorem diagonal_mem_subspace {S : Type*} [LinearOrder S] [OrderBot S] [NoMaxOrder S]
    (s : Set (G S)) (z : OmittedColumn.Space S) (k : K)
    (hz : diagonal U z ∈ supported U s) :
    diagonal U (⟨WithLp.toLp 2 (z,k)⟩ : OmittedColumn.BanachSum S K) ∈ subspace K U S s := by
  change (AddHilbertSummand.picture (I := S) U K (diagonal U _)).fst ∈ supported U s
  rw [AddHilbertSummand.picture_diagonal]
  exact hz

theorem relabel_diagonal (s : Pos) (z : OmittedColumn.Space I) (w : OmittedColumn.Space J)
    (k : K) (h : transport U s.labels s.bot_eq d (diagonal U z) = diagonal U w) :
    relabel K U d s (diagonal U (⟨WithLp.toLp 2 (z,k)⟩ : OmittedColumn.BanachSum I K)) =
      diagonal U (⟨WithLp.toLp 2 (w,k)⟩ : OmittedColumn.BanachSum J K) := by
  let E := AddHilbertSummand.picture (I := I) U K
  let F := AddHilbertSummand.picture (I := J) U K
  apply F.injective
  change F (F.symm (rearrange K U d s (E (diagonal U _)))) = F (diagonal U _)
  rw [F.apply_symm_apply, AddHilbertSummand.picture_diagonal, AddHilbertSummand.picture_diagonal]
  change WithLp.toLp 2 (transport U s.labels s.bot_eq d (diagonal U z), diagonal U k) =
    WithLp.toLp 2 (diagonal U w, diagonal U k)
  rw [h]

variable (hU : (U : Filter ℕ) ≤ atTop)

def ballPosition (s : Pos) :
    Alignment.Position (BanachBallPower.analyticPowerPre U (OmittedColumn.BanachSum I K))
      (BanachBallPower.analyticPowerPre U (OmittedColumn.BanachSum J K)) where
  P := BanachBallPower.banachPre ↥(subspace K U I (Set.range s.left))
  left := BanachBallPower.ballEmbedding (subspace K U I (Set.range s.left)).subtypeₗᵢ
  right := BanachBallPower.ballEmbedding
    ({ toLinearMap := (relabel K U d s).toLinearMap.comp (subspace K U I (Set.range s.left)).subtype
       norm_map' := fun x => relabel_norm K U d hU s x.property } :
        ↥(subspace K U I (Set.range s.left)) →ₗᵢ[ℝ] B J)

abbrev positions :=
  Set.range (ballPosition K U d hU)

private def extendBall {s t : Pos} (h : s.Extends t) (r : ℚ≥0)
    (x : (ballPosition K U d hU s).P.Carrier r) : (ballPosition K U d hU t).P.Carrier r :=
  Alignment.changeSubmodule _ _ r x (subspace_mono K U h.1 x.val.property)

private theorem extendBall_left {s t : Pos} (h : s.Extends t) (r : ℚ≥0)
    (x : (ballPosition K U d hU s).P.Carrier r) :
    (ballPosition K U d hU s).left r x =
      (ballPosition K U d hU t).left r (extendBall K U d hU h r x) :=
  (Alignment.changeSubmodule_forget _ _ r x (subspace_mono K U h.1 x.val.property)).symm

private theorem ballPosition_right_val (s : Pos) (r : ℚ≥0)
    (x : (ballPosition K U d hU s).P.Carrier r) :
    ((ballPosition K U d hU s).right r x).val = relabel K U d s x.val.val := rfl

private theorem ballPosition_left_val (s : Pos) (r : ℚ≥0)
    (x : (ballPosition K U d hU s).P.Carrier r) :
    ((ballPosition K U d hU s).left r x).val = x.val.val := rfl

private theorem extendBall_val {s t : Pos} (h : s.Extends t) (r : ℚ≥0)
    (x : (ballPosition K U d hU s).P.Carrier r) :
    (extendBall K U d hU h r x).val.val = x.val.val :=
  (ballPosition_left_val K U d hU t r (extendBall K U d hU h r x)).symm.trans
    ((congrArg Subtype.val (extendBall_left K U d hU h r x).symm).trans
      (ballPosition_left_val K U d hU s r x))

private theorem extendBall_right {s t : Pos} (h : s.Extends t) (r : ℚ≥0)
    (x : (ballPosition K U d hU s).P.Carrier r) :
    (ballPosition K U d hU s).right r x =
      (ballPosition K U d hU t).right r (extendBall K U d hU h r x) :=
  Subtype.ext ((ballPosition_right_val K U d hU s r x).trans
    ((relabel_eq_if_extends K U d h x.val.property).trans
      ((congrArg (relabel K U d t) (extendBall_val K U d hU h r x).symm).trans
        (ballPosition_right_val K U d hU t r (extendBall K U d hU h r x)).symm)))

private theorem extend_assignment {s t : Pos} (h : s.Extends t)
    {n : ℕ} {Γ : Context language n} (c : (ballPosition K U d hU s).P.Assignment Γ) (r : ℚ≥0)
    (x : (ballPosition K U d hU t).P.Carrier r) :
    Alignment.Matched (positions K U d hU)
      (Alignment.cons r ((ballPosition K U d hU t).left r x) ((ballPosition K U d hU s).left.mapAssignment c))
      (Alignment.cons r ((ballPosition K U d hU t).right r x) ((ballPosition K U d hU s).right.mapAssignment c)) :=
  Alignment.matched_cons_of_commuting (positions K U d hU) ⟨t,rfl⟩ c x
    (extendBall K U d hU h) (extendBall_left K U d hU h) (extendBall_right K U d hU h)

private theorem dense_algebraic_ball (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S]
    (r : ℚ≥0) :
    DenseRange (rationalNormBallMap (subspace K U S Set.univ).subtypeₗᵢ r) :=
  denseRange_rationalNormBallMap _ (subspace_dense K U S).denseRange_val r

private theorem match_left (s : Pos) {n : ℕ} {Γ : Context language n}
    (c : (ballPosition K U d hU s).P.Assignment Γ) (r : ℚ≥0)
    (x : RationalNormBall ↥(subspace K U I Set.univ) r) :
    ∃ y : RationalNormBall (B J) r,
      Alignment.Matched (positions K U d hU) (Γ := Context.cons r Γ)
        (Alignment.cons r (rationalNormBallMap (subspace K U I Set.univ).subtypeₗᵢ r x)
          ((ballPosition K U d hU s).left.mapAssignment c))
        (Alignment.cons r y ((ballPosition K U d hU s).right.mapAssignment c)) := by
  obtain ⟨m,a,ha⟩ := exists_finite_support U ((projection K U I) x.val.val) x.val.property
  classical
  obtain ⟨t,ht,hs⟩ := s.extendFinsetLeft hU (Finset.univ.image a)
  have hsub : Set.range a ⊆ Set.range t.left := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hs
  let x' : (ballPosition K U d hU t).P.Carrier r :=
    Alignment.changeSubmodule _ _ r x (supported_mono U hsub ha)
  have heq : (ballPosition K U d hU t).left r x' =
      rationalNormBallMap (subspace K U I Set.univ).subtypeₗᵢ r x :=
    Alignment.changeSubmodule_forget _ _ r x (supported_mono U hsub ha)
  exact ⟨(ballPosition K U d hU t).right r x',
    Alignment.matched_cons_congr_left (positions K U d hU) r heq (extend_assignment K U d hU ht c r x')⟩

private theorem match_right (s : Pos) {n : ℕ} {Γ : Context language n}
    (c : (ballPosition K U d hU s).P.Assignment Γ) (r : ℚ≥0)
    (y : RationalNormBall ↥(subspace K U J Set.univ) r) :
    ∃ x : RationalNormBall (B I) r,
      Alignment.Matched (positions K U d hU) (Γ := Context.cons r Γ)
        (Alignment.cons r x ((ballPosition K U d hU s).left.mapAssignment c))
        (Alignment.cons r (rationalNormBallMap (subspace K U J Set.univ).subtypeₗᵢ r y)
          ((ballPosition K U d hU s).right.mapAssignment c)) := by
  obtain ⟨m,a,ha⟩ := exists_finite_support U ((projection K U J) y.val.val) y.val.property
  classical
  obtain ⟨t,ht,hs⟩ := s.extendFinsetRight hU (Finset.univ.image a)
  have hsub : Set.range a ⊆ t.labels '' Set.range t.left := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hs
  let x := (relabel K U d t).symm y.val.val
  have hx : x ∈ subspace K U I (Set.range t.left) :=
    relabel_symm_mem K U d t (supported_mono U hsub ha)
  have hxnorm : ‖x‖ = ‖y.val.val‖ := by
    rw [← relabel_norm K U d hU t hx]
    exact congrArg norm ((relabel K U d t).apply_symm_apply _)
  let x' : (ballPosition K U d hU t).P.Carrier r :=
    ⟨⟨x,hx⟩, hxnorm.trans_le y.property⟩
  have hy : (ballPosition K U d hU t).right r x' =
      rationalNormBallMap (subspace K U J Set.univ).subtypeₗᵢ r y := by
    apply Subtype.ext
    exact (relabel K U d t).apply_symm_apply _
  refine ⟨(ballPosition K U d hU t).left r x', ?_⟩
  rw [← hy]
  exact extend_assignment K U d hU ht c r x'

theorem positions_forth : Alignment.Forth (positions K U d hU) := by
  intro n Γ a b h r
  rcases h with ⟨_,⟨s,rfl⟩,c,ha,hb⟩
  subst a
  subst b
  apply (dense_algebraic_ball K U I r).mono
  intro point hpoint
  change point ∈ Set.range (rationalNormBallMap (subspace K U I Set.univ).subtypeₗᵢ r) at hpoint
  obtain ⟨x,rfl⟩ := hpoint
  exact match_left K U d hU s c r x

theorem positions_back : Alignment.Back (positions K U d hU) := by
  intro n Γ a b h r
  rcases h with ⟨_,⟨s,rfl⟩,c,ha,hb⟩
  subst a
  subst b
  apply (dense_algebraic_ball K U J r).mono
  intro point hpoint
  change point ∈ Set.range (rationalNormBallMap (subspace K U J Set.univ).subtypeₗᵢ r) at hpoint
  obtain ⟨y,rfl⟩ := hpoint
  exact match_right K U d hU s c r y

end
end YTheoryNIP.PowerBackAndForth
