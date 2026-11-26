import YTheoryNIP.AutomorphismTopology

/-! The multiplicative normal form for Banach automorphisms. -/

namespace YTheoryNIP.AutomorphismGroup

open NormFormula OmittedColumn HilbertCoordinates EmbeddingNormalForm
open ElementaryCoordinateEmbedding
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open FirstOrder OrderPresentation
open scoped NNReal FirstOrder

noncomputable section

universe u

section BallAutomorphisms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-linear surjective Banach isometry on the actual closed rational balls. -/
def ballAutomorphism (e : E ≃ₗᵢ[ℝ] E) :
    ContinuousLogic.Isomorphism (banachModel.{u,0} E) (banachModel.{u,0} E) where
  toEmbedding := standardRationalBanachBallEmbedding e.toLinearIsometry
  bijective r := ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),
    fun y => ⟨rationalNormBallMap e.symm.toLinearIsometry r y, Subtype.ext (e.apply_symm_apply y.val)⟩⟩

private theorem ball_ext {f g : ContinuousLogic.Isomorphism (banachModel.{u,0} E)
    (banachModel.{u,0} E)} (h : ∀ r x, f r x = g r x) : f = g := by
  have he := ContinuousLogic.ElementaryEmbedding.ext
    (f := ElementaryEmbedding.ofIsomorphism f) (g := ElementaryEmbedding.ofIsomorphism g) h
  have hg : f.toEmbedding = g.toEmbedding := congrArg ElementaryEmbedding.toEmbedding he
  cases f
  cases g
  cases hg
  rfl

/-- The linear-isometry representation is exactly the rational-ball automorphism type. -/
def ballAutomorphismEquiv : (E ≃ₗᵢ[ℝ] E) ≃
    ContinuousLogic.Isomorphism (banachModel.{u,0} E) (banachModel.{u,0} E) :=
  Equiv.ofBijective ballAutomorphism (by
    constructor
    · intro a b h
      ext x
      obtain ⟨r,_,hx⟩ := existsBall x
      exact congrArg (fun g : ContinuousLogic.Isomorphism (banachModel.{u,0} E)
        (banachModel.{u,0} E) => (g r ⟨x,hx⟩).val) h
    · intro g
      let f := StepOne.linearIsometryOfBallEmbedding g.toEmbedding
      have hf : Function.Surjective f := by
        intro y
        obtain ⟨r,_,hy⟩ := existsBall y
        obtain ⟨x,hx⟩ := (g.bijective r).2 ⟨y,hy⟩
        exact ⟨x.val,(StepOne.linearIsometryOfBallEmbedding_on_ball g.toEmbedding r x).trans
          (congrArg Subtype.val hx)⟩
      refine ⟨LinearIsometryEquiv.ofSurjective f hf, ?_⟩
      apply ball_ext
      intro r x
      exact Subtype.ext (StepOne.linearIsometryOfBallEmbedding_on_ball g.toEmbedding r x))

theorem ballAutomorphism_mul_apply (g h : E ≃ₗᵢ[ℝ] E) (r : ℚ≥0)
    (x : RationalNormBall E r) :
    ballAutomorphism (g*h) r x = ballAutomorphism g r (ballAutomorphism h r x) :=
  rfl

end BallAutomorphisms

variable {I : Type*} [LinearOrder I] [OrderBot I]

def orderElementary (e : I ≃o I) : ElementaryOrderMap I I := by
  letI := structureOfOrder I
  exact (ElementaryCellMap.orderStructureIso e).toElementaryEmbedding

private def orderIdentity : ElementaryOrderMap I I := orderElementary (OrderIso.refl I)

private def orderCompose (f g : ElementaryOrderMap I I) : ElementaryOrderMap I I := by
  letI := structureOfOrder I
  exact f.comp g

private def orderOfSurjection (f : ElementaryOrderMap I I) (hf : Function.Surjective f) :
    I ≃o I where
  toEquiv := Equiv.ofBijective f ⟨(indexEmbedding f).injective, hf⟩
  map_rel_iff' := fun {i j} => not_lt.symm.trans ((not_congr (lt_iff f (i := j) (j := i))).trans not_lt)

omit [OrderBot I] in
private theorem orderElementary_ofSurjection (f : ElementaryOrderMap I I)
    (hf : Function.Surjective f) : orderElementary (orderOfSurjection f hf) = f := by
  letI := structureOfOrder I
  exact FirstOrder.Language.ElementaryEmbedding.ext fun _ => rfl

/-- The linear span of the row and column axes is dense in the Hilbert coordinate space. -/
theorem coordinateAxes_dense :
    Dense (Submodule.span ℝ (Set.range (Sum.elim (row : I → Space I) col)) : Set (Space I)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_coordinates I (Columns I))

private theorem coordinate_ext {A B : Space I →ₗᵢ[ℝ] Space I}
    (hr : ∀ i : I, A (row i) = B (row i))
    (hc : ∀ j : Columns I, A (col j) = B (col j)) : A = B := by
  ext x
  apply isClosed_property (coordinateAxes_dense (I := I)).denseRange_val
    (isClosed_eq A.continuous B.continuous) ?_ x
  intro z
  have h : Submodule.span ℝ (Set.range (Sum.elim (row : I → Space I) col)) ≤
      (A.toLinearMap - B.toLinearMap).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i | j
    · exact sub_eq_zero.mpr (hr i)
    · exact sub_eq_zero.mpr (hc j)
  exact sub_eq_zero.mp (h z.property)

private theorem coordinate_id (z : Space I) : coordinateMap (orderIdentity (I := I)) z = z := by
  have h : coordinateMap (orderIdentity (I := I)) = LinearIsometry.id := by
    apply coordinate_ext
    · intro i
      rw [coordinateMap_row]; rfl
    · intro j
      rw [coordinateMap_col]; rfl
  rw [h]
  rfl

private theorem coordinate_comp (f g : ElementaryOrderMap I I) (z : Space I) :
    coordinateMap (orderCompose f g) z = coordinateMap f (coordinateMap g z) := by
  have h : coordinateMap (orderCompose f g) = (coordinateMap f).comp (coordinateMap g) := by
    apply coordinate_ext
    · intro i
      change coordinateMap (orderCompose f g) (row i) = coordinateMap f (coordinateMap g (row i))
      rw [coordinateMap_row, coordinateMap_row, coordinateMap_row]
      rfl
    · intro j
      change coordinateMap (orderCompose f g) (col j) = coordinateMap f (coordinateMap g (col j))
      rw [coordinateMap_col, coordinateMap_col, coordinateMap_col]
      rfl
  rw [h]
  rfl

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

abbrev Factors (I K : Type*) [LinearOrder I] [NormedAddCommGroup K] [InnerProductSpace ℝ K] :=
  Sign × (I ≃o I) × (K ≃ₗᵢ[ℝ] K)

private def data (p : Factors I K) : Data I I K K :=
  ⟨orderElementary p.2.1, p.1, p.2.2.toLinearIsometry⟩

private def oneData : Data I I K K := ⟨orderIdentity,1,LinearIsometry.id⟩

private def composeData (a b : Data I I K K) : Data I I K K :=
  ⟨orderCompose a.order b.order, a.sign * b.sign, a.hilbert.comp b.hilbert⟩

variable [NoMaxOrder I]

private theorem oneData_apply (x : BanachSum I K) : oneData.linearMap x = x := by
  apply (hilbertEquiv I K).injective
  have h := (oneData (I := I) (K := K)).linearMap_val x.val.fst x.val.snd
  change (oneData.linearMap x).val = _ at h
  change (oneData.linearMap x).val = x.val
  rw [h]
  change WithLp.toLp 2 ((1 : ℝ) • coordinateMap orderIdentity x.val.fst,x.val.snd) = x.val
  rw [coordinate_id, one_smul]
  rfl

private theorem composeData_apply (a b : Data I I K K) (x : BanachSum I K) :
    (composeData a b).linearMap x = a.linearMap (b.linearMap x) := by
  apply (hilbertEquiv I K).injective
  let y := b.linearMap x
  have h := (composeData a b).linearMap_val x.val.fst x.val.snd
  have hb := b.linearMap_val x.val.fst x.val.snd
  have ha := a.linearMap_val y.val.fst y.val.snd
  change ((composeData a b).linearMap x).val = _ at h
  change y.val = _ at hb
  change (a.linearMap y).val = _ at ha
  change ((composeData a b).linearMap x).val = (a.linearMap y).val
  rw [h,ha,hb]
  change WithLp.toLp 2 ((a.sign.val * b.sign.val) •
    coordinateMap (orderCompose a.order b.order) x.val.fst, a.hilbert (b.hilbert x.val.snd)) =
    WithLp.toLp 2 (a.sign.val • coordinateMap a.order
      (b.sign.val • coordinateMap b.order x.val.fst), a.hilbert (b.hilbert x.val.snd))
  rw [coordinate_comp, map_smul, smul_smul]

omit [OrderBot I] [NoMaxOrder I] in
private theorem data_mul (a b : Factors I K) : data (a*b) = composeData (data a) (data b) := by
  letI := structureOfOrder I
  have h : (data (a*b)).order = (composeData (data a) (data b)).order :=
    FirstOrder.Language.ElementaryEmbedding.ext fun _ => rfl
  cases a
  cases b
  exact congrArg (fun f => Data.mk f _ _) h

variable [Countable I] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

private def dataIsometry (d : Data I I K K) : BanachSum I K →ₗᵢ[ℝ] BanachSum I K where
  toLinearMap := d.linearMap
  norm_map' x := by
    obtain ⟨r,_,hx⟩ := existsBall x
    let p : RationalNormBall (BanachSum I K) r := ⟨x,hx⟩
    let f := StepOne.linearIsometryOfBallEmbedding (converse d).toEmbedding
    have h : f x = d.linearMap x :=
      (StepOne.linearIsometryOfBallEmbedding_on_ball _ r p).trans (converse_val d r p)
    rw [← h]
    exact f.norm_map x

variable [SuccOrder I]

private def recoveredData (hI : ModelsNat I) (e : BanachSum I K ≃ₗᵢ[ℝ] BanachSum I K) :
    Data I I K K :=
  forward hI hI (BanachBallPower.ballElementaryOfEquiv e)

private theorem recoveredData_apply (hI : ModelsNat I)
    (e : BanachSum I K ≃ₗᵢ[ℝ] BanachSum I K) (x : BanachSum I K) :
    (recoveredData hI e).linearMap x = e x := by
  obtain ⟨r,_,hx⟩ := existsBall x
  exact (forward_val hI hI (BanachBallPower.ballElementaryOfEquiv e) r ⟨x,hx⟩).symm

/-- The normal-form map is onto precisely when both component embeddings are onto. -/
theorem surjective_iff (hI : ModelsNat I) (d : Data I I K K) :
    Function.Surjective d.linearMap ↔ Function.Surjective d.order ∧ Function.Surjective d.hilbert := by
  constructor
  · intro hd
    let e := LinearIsometryEquiv.ofSurjective (dataIsometry d) hd
    let b := recoveredData hI e.symm
    have hcomp : composeData d b = oneData := by
      apply data_unique
      apply LinearMap.ext
      intro x
      rw [composeData_apply, recoveredData_apply, oneData_apply]
      exact e.apply_symm_apply x
    exact ⟨fun i => ⟨b.order i, congrArg (fun a : Data I I K K => a.order i) hcomp⟩,
      fun k => ⟨b.hilbert k, congrArg (fun a : Data I I K K => a.hilbert k) hcomp⟩⟩
  · rintro ⟨hf,hv⟩
    let f := orderOfSurjection d.order hf
    let v := LinearIsometryEquiv.ofSurjective d.hilbert hv
    let b : Data I I K K := ⟨orderElementary f.symm,d.sign⁻¹,v.symm.toLinearIsometry⟩
    have ho : (composeData d b).order = orderIdentity := by
      letI := structureOfOrder I
      exact FirstOrder.Language.ElementaryEmbedding.ext fun i => f.apply_symm_apply i
    have hs : (composeData d b).sign = 1 := mul_inv_cancel _
    have hk : (composeData d b).hilbert = LinearIsometry.id := by
      ext k
      exact v.apply_symm_apply k
    have hcomp : composeData d b = oneData := by
      change orderCompose d.order b.order = orderIdentity at ho
      change d.sign * b.sign = 1 at hs
      change d.hilbert.comp b.hilbert = LinearIsometry.id at hk
      change Data.mk (orderCompose d.order b.order) (d.sign * b.sign) (d.hilbert.comp b.hilbert) =
        Data.mk orderIdentity 1 LinearIsometry.id
      rw [ho,hs,hk]
    intro x
    exact ⟨b.linearMap x, (composeData_apply d b x).symm.trans (hcomp ▸ oneData_apply x)⟩

/-- Multiply the coordinate summand by the sign, relabel the axes, and apply the Hilbert factor. -/
def assemble (hI : ModelsNat I) (a : Factors I K) : BanachSum I K ≃ₗᵢ[ℝ] BanachSum I K :=
  LinearIsometryEquiv.ofSurjective (dataIsometry (data a))
    ((surjective_iff hI (data a)).mpr ⟨a.2.1.surjective, a.2.2.surjective⟩)

theorem assemble_apply (hI : ModelsNat I) (a : Factors I K) (z : Space I) (k : K) :
    (assemble hI a ⟨WithLp.toLp 2 (z,k)⟩).val =
      WithLp.toLp 2 (a.1.val • coordinateMap (orderElementary a.2.1) z,a.2.2 k) :=
  (data a).linearMap_val z k

/-- Multiplicative version of the normal-form bijection. -/
def automorphismMulEquiv (hI : ModelsNat I) :
    Factors I K ≃* (BanachSum I K ≃ₗᵢ[ℝ] BanachSum I K) :=
  { Equiv.ofBijective (assemble hI) (by
      constructor
      · intro a b he
        have hd : data a = data b := data_unique (congrArg
          (fun e : BanachSum I K ≃ₗᵢ[ℝ] BanachSum I K => e.toLinearEquiv.toLinearMap) he)
        refine Prod.ext (congrArg Data.sign hd) (Prod.ext ?_ ?_)
        · ext i
          exact congrArg (fun d : Data I I K K => d.order i) hd
        · ext k
          exact congrArg (fun d : Data I I K K => d.hilbert k) hd
      · intro e
        let d := recoveredData hI e
        have hs : Function.Surjective d.linearMap := fun x => by
          obtain ⟨y,hy⟩ := e.surjective x
          exact ⟨y,(recoveredData_apply hI e y).trans hy⟩
        obtain ⟨hf,hv⟩ := (surjective_iff hI d).mp hs
        let a : Factors I K := ⟨d.sign, orderOfSurjection d.order hf,
          LinearIsometryEquiv.ofSurjective d.hilbert hv⟩
        have he : data a = d := by
          change Data.mk (orderElementary (orderOfSurjection d.order hf)) d.sign d.hilbert = d
          rw [orderElementary_ofSurjection]
        refine ⟨a, ?_⟩
        ext x
        change (data a).linearMap x = e x
        rw [he]
        exact recoveredData_apply hI e x) with
    map_mul' := fun a b => by
      ext x
      change (data (a*b)).linearMap x = (data a).linearMap ((data b).linearMap x)
      rw [data_mul, composeData_apply] }

end
end YTheoryNIP.AutomorphismGroup
