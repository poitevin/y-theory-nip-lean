import YTheoryNIP.InitialCoordinateEmbedding
import YTheoryNIP.StepFour

/-! The canonical coordinate map for an elementary embedding of the index orders. -/

namespace YTheoryNIP.ElementaryCoordinateEmbedding

open NormFormula NormFormula.BanachUltrapower Filter FirstOrder
open OmittedColumn OmittedColumnPower CoordinatePositions OrderPowerTypes
open CoordinatePowerRelabel FinitePowerCoordinates PowerBackAndForth OrderPowerRelabel UltrapowerMaps
open HilbertCoordinates OrderPresentation ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped FirstOrder NNReal Topology

noncomputable section

abbrev ElementaryOrderMap (I J : Type*) [LT I] [LT J] :=
  @FirstOrder.Language.ElementaryEmbedding OrderRelativization.orderLanguage I J
    (structureOfOrder I) (structureOfOrder J)

section OrderMaps

variable {I J : Type*} [LinearOrder I] [LinearOrder J]

theorem sameType (f : ElementaryOrderMap I J) {n : ℕ} (a : Fin n → I) :
    SameType a (f ∘ a) := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  intro φ
  have h := f.map_boundedFormula φ (default : Empty → I) a
  unfold realizes
  convert h.symm using 3

theorem lt_iff (f : ElementaryOrderMap I J) {i j : I} : f i < f j ↔ i < j :=
  ((sameType f ![i,j]).lt_iff 0 1).symm

theorem map_covBy (f : ElementaryOrderMap I J) {i j : I} (h : i ⋖ j) : f i ⋖ f j :=
  ((sameType f ![i,j]).covBy_iff 0 1).mp h

def indexEmbedding (f : ElementaryOrderMap I J) : I ↪ J := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  exact f.toEmbedding.toEmbedding

variable [OrderBot I] [OrderBot J]

theorem map_bot (f : ElementaryOrderMap I J) : f ⊥ = ⊥ :=
  ((sameType f (fun _ : Fin 1 => ⊥)).bot_iff 0).mp rfl

end OrderMaps

variable {I J : Type*} [LinearOrder I] [LinearOrder J] [OrderBot I] [OrderBot J]

def columnMap (f : ElementaryOrderMap I J) : Columns I ↪ Columns J where
  toFun i := ⟨f i.val, by rw [← map_bot f]; exact (lt_iff f).mpr i.property⟩
  inj' _ _ h := Subtype.ext ((indexEmbedding f).injective (congrArg Subtype.val h))

def coordinateMap (f : ElementaryOrderMap I J) : Space I →ₗᵢ[ℝ] Space J :=
  (includeL2 (indexEmbedding f)).withLpProdMap 2 (includeL2 (columnMap f))

theorem coordinateMap_row (f : ElementaryOrderMap I J) (i : I) :
    coordinateMap f (row i) = row (f i) := by
  change WithLp.toLp 2 (includeL2 (indexEmbedding f) (unit i), includeL2 (columnMap f) 0) = _
  rw [InitialCoordinateEmbedding.includeL2_unit, map_zero]
  rfl

theorem coordinateMap_col (f : ElementaryOrderMap I J) (j : Columns I) :
    coordinateMap f (col j) = col (columnMap f j) := by
  change WithLp.toLp 2 (includeL2 (indexEmbedding f) 0, includeL2 (columnMap f) (unit j)) = _
  rw [InitialCoordinateEmbedding.includeL2_unit, map_zero]
  rfl

variable [NoMaxOrder I] [NoMaxOrder J]

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def linearMap (f : ElementaryOrderMap I J) : BanachSum I K →ₗ[ℝ] BanachSum J K :=
  (hilbertEquiv J K).symm.toLinearMap.comp
    ((((coordinateMap f).withLpProdMap 2 (LinearIsometry.id : K →ₗᵢ[ℝ] K)).toLinearMap).comp
      (hilbertEquiv I K).toLinearMap)

theorem linearMap_val (f : ElementaryOrderMap I J) (z : Space I) (k : K) :
    (linearMap K f ⟨WithLp.toLp 2 (z,k)⟩).val = WithLp.toLp 2 (coordinateMap f z,k) := rfl

variable [Countable I] [Countable J]

omit [NoMaxOrder I] [NoMaxOrder J] [Countable I] [Countable J] in
private theorem diagonalSameType (U : Ultrafilter ℕ) (f : ElementaryOrderMap I J)
    {n : ℕ} (a : Fin n → I) :
    SameType (fun i => constIndex U (a i)) (fun i => constIndex U (f (a i))) := by
  intro φ
  rw [show (fun i => constIndex U (a i)) = (fun i => ((fun _ : ℕ => a i) : GermOf U I)) from rfl,
    show (fun i => constIndex U (f (a i))) = (fun i => ((fun _ : ℕ => f (a i)) : GermOf U J)) from rfl,
    realizes_germ, realizes_germ]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ => sameType f a φ)

private theorem exists_matchingLabels (U : Ultrafilter ℕ) (f : ElementaryOrderMap I J)
    {n : ℕ} (a : Fin n → I) :
    ∃ p : GermOf U I ≃ GermOf U J, p ⊥ = ⊥ ∧
      ∀ i, p (constIndex U (a i)) = constIndex U (f (a i)) := by
  classical
  induction n with
  | zero =>
    let p := germCongr U (OrderPowerRelabel.basedEquiv (I := I) (J := J))
    refine ⟨p, ?_, fun i => i.elim0⟩
    change constIndex U (OrderPowerRelabel.basedEquiv (I := I) (J := J) ⊥) = ⊥
    rw [OrderPowerRelabel.basedEquiv_bot]
    rfl
  | succ n ih =>
    let b := Fin.init a
    obtain ⟨e, hbot, he⟩ := ih b
    let s : Position (I := I) (J := J) U :=
      ⟨n, fun i => constIndex U (b i), e, hbot, by
        have h : e ∘ (fun i => constIndex U (b i)) = (fun i => constIndex U (f (b i))) := funext he
        rw [h]
        exact diagonalSameType U f b⟩
    have hs : SameType (Fin.snoc s.left (constIndex U (a (Fin.last n))))
        (Fin.snoc (s.labels ∘ s.left) (constIndex U (f (a (Fin.last n))))) := by
      have hl : Fin.snoc s.left (constIndex U (a (Fin.last n))) = fun i => constIndex U (a i) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; rfl
      have hr : Fin.snoc (s.labels ∘ s.left) (constIndex U (f (a (Fin.last n)))) =
          fun i => constIndex U (f (a i)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; exact he j
      rw [hl, hr]
      exact diagonalSameType U f a
    obtain ⟨t, ht, _, hlast⟩ := s.append _ _ hs
    refine ⟨t.labels, t.bot_eq, fun i => Fin.lastCases hlast (fun j => ?_) i⟩
    exact (ht.2 (Set.mem_range_self j)).symm.trans (he j)

/-- The finite back-and-forth can start with any tuple and its prescribed image. -/
theorem exists_diagonalPosition (U : Ultrafilter ℕ) (f : ElementaryOrderMap I J)
    {n : ℕ} (a : Fin n → I) :
    ∃ p : Position (I := I) (J := J) U,
      (Set.range p.left = Set.range (fun i => constIndex U (a i))) ∧
      ∀ i, p.labels (constIndex U (a i)) = constIndex U (f (a i)) := by
  obtain ⟨e, hbot, he⟩ := exists_matchingLabels U f a
  refine ⟨⟨n, fun i => constIndex U (a i), e, hbot, ?_⟩, rfl, he⟩
  rw [show e ∘ (fun i => constIndex U (a i)) = (fun i => constIndex U (f (a i))) from funext he]
  exact diagonalSameType U f a

private def axisLabel : I ⊕ Columns I → I := Sum.elim id Subtype.val

private def axis : I ⊕ Columns I → Space I := Sum.elim row col

private def finiteSpan (s : Set I) : Submodule ℝ (Space I) :=
  Submodule.span ℝ (axis '' (axisLabel ⁻¹' s))

omit [NoMaxOrder I] [Countable I] in
private theorem finiteSpan_mono {s t : Set I} (h : s ⊆ t) :
    finiteSpan s ≤ finiteSpan t :=
  Submodule.span_mono (Set.image_mono (Set.preimage_mono h))

omit [NoMaxOrder I] [Countable I] in
private theorem exists_finiteSpan {z : Space I} (hz : z ∈ finiteSpan (Set.univ : Set I)) :
    ∃ s : Finset I, z ∈ finiteSpan (s : Set I) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, _, rfl⟩
    exact ⟨{axisLabel i}, Submodule.subset_span ⟨i, by simp, rfl⟩⟩
  · exact ⟨∅, (finiteSpan _).zero_mem⟩
  · rintro x y _ _ ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s ∪ t, (finiteSpan _).add_mem
      (finiteSpan_mono (by simp : (s : Set I) ⊆ ↑(s ∪ t)) hs)
      (finiteSpan_mono (by simp : (t : Set I) ⊆ ↑(s ∪ t)) ht)⟩
  · rintro r x _ ⟨s, hs⟩
    exact ⟨s, (finiteSpan _).smul_mem r hs⟩

private abbrev algebraic : Submodule ℝ (BanachSum I K) :=
  (finiteSpan (Set.univ : Set I)).comap
    ((WithLp.fstL 2 ℝ (Space I) K).toLinearMap.comp (hilbertEquiv I K).toLinearMap)

omit [Countable I] in
private theorem algebraic_dense : Dense (algebraic (I := I) K : Set (BanachSum I K)) := by
  have h : Dense (finiteSpan (Set.univ : Set I) : Set (Space I)) := by
    rw [dense_iff_closure_eq]
    change ((finiteSpan (Set.univ : Set I)).topologicalClosure : Set (Space I)) = Set.univ
    simpa only [finiteSpan, Set.preimage_univ, Set.image_univ, axis, Submodule.top_coe] using
      congrArg (fun P : Submodule ℝ (Space I) => (P : Set (Space I))) (span_coordinates I (Columns I))
  let E := (hilbertEquiv I K).toHomeomorph.trans (WithLp.homeomorphProd 2 _ _)
  have hE : E ⁻¹' ((finiteSpan (Set.univ : Set I) : Set (Space I)) ×ˢ (Set.univ : Set K)) =
      (algebraic (I := I) K : Set (BanachSum I K)) := by
    ext x
    change (x.val.fst ∈ finiteSpan Set.univ ∧ True) ↔ x.val.fst ∈ finiteSpan Set.univ
    exact ⟨And.left, fun h => ⟨h,trivial⟩⟩
  rw [← hE]
  exact E.isOpenQuotientMap.dense_preimage_iff.mpr (h.prod dense_univ)

omit [NoMaxOrder I] [Countable I] in
private theorem diagonal_row (U : Ultrafilter ℕ) (i : I) :
    diagonal U (row (J := Columns I) i) = indexedFamily U (.inl (constIndex U i)) :=
  diagonal_eq_germVector U row
    (fun k => ((coordinates_orthonormal I (Columns I)).norm_eq_one (.inl k)).le) i

omit [NoMaxOrder I] [Countable I] in
private theorem diagonal_col (U : Ultrafilter ℕ) (j : Columns I) :
    diagonal U (col (I := I) j) = indexedFamily U (.inr (constIndex U j)) :=
  diagonal_eq_germVector U col
    (fun k => ((coordinates_orthonormal I (Columns I)).norm_eq_one (.inr k)).le) j

variable (U : Ultrafilter ℕ) (f : ElementaryOrderMap I J)

private theorem position_visible (p : Position (I := I) (J := J) U) {s : Set I}
    (hp : ∀ i ∈ s, constIndex U i ∈ Set.range p.left ∧
      p.labels (constIndex U i) = constIndex U (f i))
    {z : Space I} (hz : z ∈ finiteSpan s) :
    diagonal U z ∈ supported U (Set.range p.left) ∧
    transport U p.labels p.bot_eq (Lemma37.invisibleIso U) (diagonal U z) =
      diagonal U (coordinateMap f z) := by
  let L := (transport U p.labels p.bot_eq (Lemma37.invisibleIso U)).toLinearMap.comp
    ((diagonalIsometry U : Space I →ₗᵢ[ℝ] Power (I := I) U).toLinearMap)
  let R := (diagonalIsometry U : Space J →ₗᵢ[ℝ] Power (I := J) U).toLinearMap.comp
    (coordinateMap f).toLinearMap
  have h : finiteSpan s ≤ (supported U (Set.range p.left)).comap
      (diagonalIsometry U : Space I →ₗᵢ[ℝ] Power (I := I) U).toLinearMap ⊓ (L-R).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hm := hp (axisLabel i) hi
    change diagonal U (axis i) ∈ supported U (Set.range p.left) ∧
      L (axis i) - R (axis i) = 0
    rw [sub_eq_zero]
    rcases i with i | i
    · change diagonal U (row i) ∈ _ ∧ transport U p.labels p.bot_eq _ (diagonal U (row i)) =
        diagonal U (coordinateMap f (row i))
      rw [coordinateMap_row, diagonal_row, diagonal_row]
      refine ⟨supported_axis U _ _ hm.1, ?_⟩
      unfold transport
      rw [hilbertRelabel_axis]
      exact congrArg (fun j => indexedFamily U (.inl j)) hm.2
    · change diagonal U (col i) ∈ _ ∧ transport U p.labels p.bot_eq _ (diagonal U (col i)) =
        diagonal U (coordinateMap f (col i))
      rw [coordinateMap_col, diagonal_col, diagonal_col]
      refine ⟨supported_axis U _ _ hm.1, ?_⟩
      unfold transport
      rw [hilbertRelabel_axis]
      rw [axis_of_label U p.labels p.bot_eq (.inr (constIndex U i))
        (.inr (constIndex U (columnMap f i))) rfl hm.2]
  exact ⟨(h hz).1, sub_eq_zero.mp (h hz).2⟩

private theorem position_sum (p : Position (I := I) (J := J) U) {s : Set I}
    (hp : ∀ i ∈ s, constIndex U i ∈ Set.range p.left ∧
      p.labels (constIndex U i) = constIndex U (f i))
    {x : BanachSum I K} (hx : x.val.fst ∈ finiteSpan s) :
    diagonal U x ∈ subspace K U I (Set.range p.left) ∧
    relabel K U (Lemma37.invisibleIso U) p (diagonal U x) = diagonal U (linearMap K f x) := by
  obtain ⟨hm,he⟩ := position_visible U f p hp hx
  exact ⟨diagonal_mem_subspace K U _ _ _ hm,
    relabel_diagonal K U _ p _ _ x.val.snd he⟩

private theorem exists_position_finset (s : Finset I) :
    ∃ p : Position (I := I) (J := J) U, ∀ i ∈ s, constIndex U i ∈ Set.range p.left ∧
      p.labels (constIndex U i) = constIndex U (f i) := by
  classical
  let e := Fintype.equivFin ↥s
  let a : Fin (Fintype.card ↥s) → I := Subtype.val ∘ e.symm
  obtain ⟨p, hp, hm⟩ := exists_diagonalPosition U f a
  refine ⟨p, fun i hi => ?_⟩
  let j := e ⟨i,hi⟩
  have hj : a j = i := congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)
  exact ⟨by rw [hp]; exact ⟨j, congrArg (constIndex U) hj⟩, by simpa only [hj] using hm j⟩

omit [Countable I] [Countable J] in
private theorem linearMap_continuous : Continuous (linearMap K f) :=
  (hilbertEquiv J K).symm.continuous.comp
    (((coordinateMap f).withLpProdMap 2 (LinearIsometry.id : K →ₗᵢ[ℝ] K)).continuous.comp
      (hilbertEquiv I K).continuous)

theorem linearMap_norm (x : BanachSum I K) : ‖linearMap K f x‖ = ‖x‖ := by
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  apply isClosed_property (algebraic_dense (I := I) K).denseRange_val
    (isClosed_eq (linearMap_continuous K f).norm continuous_norm) ?_ x
  intro a
  obtain ⟨s,hs⟩ := exists_finiteSpan (z := a.val.val.fst) a.property
  obtain ⟨p,hp⟩ := exists_position_finset U f s
  obtain ⟨hm,he⟩ := position_sum K U f p hp (x := a.val) hs
  change ‖linearMap K f a.val‖ = ‖a.val‖
  rw [← (diagonalIsometry U).norm_map (linearMap K f a.val)]
  change ‖diagonal U (linearMap K f a.val)‖ = ‖a.val‖
  rw [← he,
    relabel_norm K U (Lemma37.invisibleIso U) hU p hm]
  exact (diagonalIsometry U).norm_map a.val

def isometry : BanachSum I K →ₗᵢ[ℝ] BanachSum J K where
  toLinearMap := linearMap K f
  norm_map' := linearMap_norm K f

/-- The finite positions fix the prescribed map on dense subsets of each closed ball. -/
theorem isElementary : (BanachBallPower.ballEmbedding (isometry K f)).IsElementary := by
  classical
  obtain ⟨U,hU⟩ := UltrapowerBlocks.exists_nonprincipal
  let d := Lemma37.invisibleIso (I := I) (J := J) U
  let F := BanachBallPower.ballEmbedding (isometry K f)
  let incl := BanachBallPower.ballEmbedding (algebraic (I := I) K).subtypeₗᵢ
  let E₁ := BanachBallPower.diagonalElementary U (BanachSum I K)
  let E₂ := BanachBallPower.diagonalElementary U (BanachSum J K)
  intro n Γ φ a
  have hd : DenseRange (incl.mapAssignment (Γ := Γ)) :=
    DenseRange.piMap fun k =>
      denseRange_rationalNormBallMap _ (algebraic_dense (I := I) K).denseRange_val (Γ k)
  change φ.realize _ a = φ.realize _ (F.mapAssignment a)
  apply isClosed_property hd
    (isClosed_eq (φ.realize_uniformContinuous _).continuous
      ((φ.realize_uniformContinuous _).continuous.comp F.mapAssignment_continuous)) ?_ a
  intro b
  let a' := incl.mapAssignment b
  have hs (i : Fin n) : ∃ s : Finset I, (a' i).val.val.fst ∈ finiteSpan (s : Set I) :=
    exists_finiteSpan (b i).val.property
  choose s hs using hs
  let t := Finset.univ.biUnion s
  obtain ⟨p,hp⟩ := exists_position_finset U f t
  have hm (i : Fin n) := position_sum K U f p hp
    (finiteSpan_mono (by
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩ : (s i : Set I) ⊆ ↑t) (hs i))
  have hmatch : Alignment.Matched (positions K U d hU) (E₁.mapAssignment a')
      (E₂.mapAssignment (F.mapAssignment a')) := by
    let P := ballPosition K U d hU p
    let args : P.P.Assignment Γ := fun i =>
      ⟨⟨diagonal U (a' i).val,(hm i).1⟩,
        ((diagonalIsometry U).norm_map (a' i).val).trans_le (a' i).property⟩
    refine ⟨P,⟨p,rfl⟩,args,?_,?_⟩
    · funext i
      apply Subtype.ext
      exact BanachBallPower.diagonalElementary_val U (BanachSum I K) (Γ i) (a' i)
    · funext i
      apply Subtype.ext
      change (E₂ (Γ i) (F (Γ i) (a' i))).val = relabel K U d p (diagonal U (a' i).val)
      rw [BanachBallPower.diagonalElementary_val]
      exact (hm i).2.symm
  exact (E₁.map_formula φ a').trans
    ((Alignment.realizes_eq (positions K U d hU) (positions_forth K U d hU)
      (positions_back K U d hU) φ _ _ hmatch).trans
      (E₂.map_formula φ (F.mapAssignment a')).symm)

def elementary : ContinuousLogic.ElementaryEmbedding
    (banachModel (BanachSum I K)) (banachModel (BanachSum J K)) :=
  ⟨BanachBallPower.ballEmbedding (isometry K f), isElementary K f⟩

/-- On each closed ball the elementary embedding has the specified coordinate action. -/
theorem elementary_val (r : ℚ≥0) (x : RationalNormBall (BanachSum I K) r) :
    (elementary K f r x).val.val = WithLp.toLp 2 (coordinateMap f x.val.val.fst,x.val.val.snd) :=
  rfl

end
end YTheoryNIP.ElementaryCoordinateEmbedding
