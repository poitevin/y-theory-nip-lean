import YTheoryNIP.PrimeModel
import YTheoryNIP.EmbeddingNormalForm
import ContinuousLogic.Types.DefinableAutomorphism

/-! Comparison of prime-model embeddings and their automorphism orbits. -/

namespace YTheoryNIP.PrimeOrbits

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open PrimeModel OmittedColumn EmbeddingNormalForm
open scoped NNReal

noncomputable section

universe u v

abbrev Balls (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  banachModel.{u,0} E

abbrev PrimeEmbedding (M : Type u) [NormedAddCommGroup M] [NormedSpace ℝ M] :=
  ElementaryEmbedding (Balls PrimeSpace) (Balls M)

private abbrev NatSum := BanachSum ℕ StepThree.ZeroHilbert

private theorem natOrderMap_unique {I : Type} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
    [SuccOrder I] (f g : ElementaryCoordinateEmbedding.ElementaryOrderMap ℕ I) : f = g := by
  letI := OrderPresentation.structureOfOrder ℕ
  letI := OrderPresentation.structureOfOrder I
  apply FirstOrder.Language.ElementaryEmbedding.ext
  intro n
  induction n with
  | zero =>
    exact (ElementaryCoordinateEmbedding.map_bot f).trans (ElementaryCoordinateEmbedding.map_bot g).symm
  | succ n h =>
    change f (Order.succ n) = g (Order.succ n)
    rw [ElementaryCellMap.map_succ, ElementaryCellMap.map_succ, h]

private theorem prime_to_presentation (P : Classification.Presentation)
    (f g : PrimeEmbedding P.Space) :
    ∃ ε : Sign, ∀ r (x : RationalNormBall PrimeSpace r),
      (g r x).val = ε.val • (f r x).val := by
  letI : SuccOrder P.Index := OrderPresentation.succOrderOfModelsNat P.modelsNat
  let E := BanachBallPower.ballElementaryOfEquiv (StepThree.baseEquiv ℕ)
  let a := forward Lemma37.nat_models P.modelsNat (f.comp E)
  let b := forward Lemma37.nat_models P.modelsNat (g.comp E)
  have ho : a.order = b.order := natOrderMap_unique _ _
  let ε : Sign := ⟨b.sign.val * a.sign.val, by
    rcases b.sign.property with h | h <;> rcases a.sign.property with h' | h' <;>
      simp only [h,h'] <;> norm_num⟩
  have ha : a.sign.val * a.sign.val = 1 := by
    rcases a.sign.property with h | h <;> rw [h] <;> norm_num
  refine ⟨ε, fun r x => ?_⟩
  let y := rationalNormBallMap (StepThree.baseEquiv ℕ).symm.toLinearIsometry r x
  have hy : E r y = x := by
    apply Subtype.ext
    exact (StepThree.baseEquiv ℕ).apply_symm_apply x.val
  have hf := forward_val Lemma37.nat_models P.modelsNat (f.comp E) r y
  have hg := forward_val Lemma37.nat_models P.modelsNat (g.comp E) r y
  change (f r (E r y)).val = a.linearMap y.val at hf
  change (g r (E r y)).val = b.linearMap y.val at hg
  rw [hy] at hf hg
  rw [hf,hg]
  apply (hilbertEquiv P.Index P.Hilbert).injective
  change (b.linearMap y.val).val = ε.val • (a.linearMap y.val).val
  have ha' := a.linearMap_val y.val.val.fst y.val.val.snd
  have hb' := b.linearMap_val y.val.val.fst y.val.val.snd
  change (a.linearMap y.val).val = _ at ha'
  change (b.linearMap y.val).val = _ at hb'
  rw [ha', hb', ← ho, ← WithLp.toLp_smul]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · let z := ElementaryCoordinateEmbedding.coordinateMap a.order y.val.val.fst
    change b.sign.val • z = (b.sign.val * a.sign.val) • (a.sign.val • z)
    rw [smul_smul, mul_assoc, ha, mul_one]
  · change b.hilbert y.val.val.snd = ε.val • a.hilbert y.val.val.snd
    rw [Subsingleton.elim y.val.val.snd 0, map_zero, map_zero, smul_zero]

def factor {A : Structure.{0,0,0,v} language} {B C : Structure.{0,0,0,u} language}
    (incl : ElementaryEmbedding B.toPrestructure C.toPrestructure)
    (f : ElementaryEmbedding A.toPrestructure C.toPrestructure)
    (h : ∀ r x, ∃ y, incl r y = f r x) : ElementaryEmbedding A.toPrestructure B.toPrestructure where
  toFun r x := Classical.choose (h r x)
  isometry r := Isometry.of_dist_eq fun x y => by
    rw [← (incl.isometry r).dist_eq, Classical.choose_spec (h r x), Classical.choose_spec (h r y)]
    exact (f.isometry r).dist_eq x y
  map_function := by
    intro n Γ r fn a
    refine (incl.toEmbedding.injective r) ?_
    rw [Classical.choose_spec (h r (A.toPrestructure.functionInterpretation fn a)),
      incl.toEmbedding.map_function, f.toEmbedding.map_function]
    congr 1
    funext i
    exact (Classical.choose_spec (h (Γ i) (a i))).symm
  map_predicate := nofun
  map_formula := by
    intro n Γ φ a
    have he : (fun i => incl (Γ i) (Classical.choose (h (Γ i) (a i)))) =
        f.toEmbedding.mapAssignment a :=
      funext fun i => Classical.choose_spec (h (Γ i) (a i))
    exact (f.map_formula φ a).trans ((congrArg (φ.realize C.toPrestructure) he.symm).trans
      (incl.map_formula φ (fun i => Classical.choose (h (Γ i) (a i)))).symm)

theorem factor_apply {A : Structure.{0,0,0,v} language} {B C : Structure.{0,0,0,u} language}
    (incl : ElementaryEmbedding B.toPrestructure C.toPrestructure)
    (f : ElementaryEmbedding A.toPrestructure C.toPrestructure)
    (h : ∀ r x, ∃ y, incl r y = f r x) (r : ℚ≥0) (x : A.Carrier r) :
    incl r (factor incl f h r x) = f r x := Classical.choose_spec (h r x)

variable {M : Type u} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]

private instance (r : ℚ≥0) : Nonempty (RationalNormBall PrimeSpace r) :=
  ⟨rationalBallZero r⟩

private def seed (f g : PrimeEmbedding M) (r : ℚ≥0) (n : ℕ) : RationalNormBall M r :=
  if n % 2 = 0 then f r (TopologicalSpace.denseSeq (RationalNormBall PrimeSpace r) (n / 2))
  else g r (TopologicalSpace.denseSeq (RationalNormBall PrimeSpace r) (n / 2))

private abbrev hull (f g : PrimeEmbedding M) := BanachSkolem.WithParameters.subspace M (seed f g)

omit [CompleteSpace M] in
private theorem into_hull (f g : PrimeEmbedding M) (r : ℚ≥0) (x : RationalNormBall PrimeSpace r) :
    (f r x).val ∈ hull f g ∧ (g r x).val ∈ hull f g := by
  let d := TopologicalSpace.denseSeq (RationalNormBall PrimeSpace r)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hc := BanachSkolem.WithParameters.subspace_closed M (seed f g)
  constructor
  · apply isClosed_property hd (hc.preimage (continuous_subtype_val.comp (f.isometry r).continuous)) _ x
    intro n
    have h := BanachSkolem.WithParameters.seed_mem M (seed f g) r (2*n)
    convert h using 1
    have hn : (2*n) / 2 = n := by omega
    simp [seed, hn, d]
  · apply isClosed_property hd (hc.preimage (continuous_subtype_val.comp (g.isometry r).continuous)) _ x
    intro n
    have h := BanachSkolem.WithParameters.seed_mem M (seed f g) r (2*n+1)
    convert h using 1
    have hn : (2*n+1) / 2 = n := by omega
    have hm : (2*n+1) % 2 ≠ 0 := by omega
    simp only [seed, if_neg hm, hn, d, Function.comp_apply]

/-- Any two elementary embeddings of the prime model into the same model
agree up to a single sign, simultaneously on every rational ball. -/
theorem embeddings_agree_sign (f g : PrimeEmbedding M) :
    ∃ ε : Sign, ∀ r (x : RationalNormBall PrimeSpace r),
      (g r x).val = ε.val • (f r x).val := by
  let N := hull f g
  let incl := BanachSkolem.WithParameters.subspaceElementary M (seed f g)
  have hc := BanachSkolem.WithParameters.subspace_complete M (seed f g)
  have hs := BanachSkolem.WithParameters.subspace_separable M (seed f g)
  have hM := (f.models_iff theoryY).mp primeSpace_models
  obtain ⟨P,⟨e⟩⟩ := @PrimeModel.exists_presentation_of_separable N _ _ hc hs
    ((incl.models_iff theoryY).mpr hM)
  have hf (r : ℚ≥0) (x : RationalNormBall PrimeSpace r) : ∃ y, incl r y = f r x := by
    exact ⟨⟨⟨(f r x).val,(into_hull f g r x).1⟩,(f r x).property⟩,Subtype.ext rfl⟩
  have hg (r : ℚ≥0) (x : RationalNormBall PrimeSpace r) : ∃ y, incl r y = g r x := by
    exact ⟨⟨⟨(g r x).val,(into_hull f g r x).2⟩,(g r x).property⟩,Subtype.ext rfl⟩
  let a := factor incl f hf
  let b := factor incl g hg
  let E := BanachBallPower.ballElementaryOfEquiv e.symm
  obtain ⟨ε,hε⟩ := prime_to_presentation P (E.comp a) (E.comp b)
  refine ⟨ε,fun r x => ?_⟩
  have h := hε r x
  change e.symm (b r x).val = ε.val • e.symm (a r x).val at h
  rw [← e.symm.map_smul] at h
  have he := congrArg (fun y : N => y.val) (e.symm.injective h)
  change (incl r (b r x)).val = ε.val • (incl r (a r x)).val at he
  rw [show incl r (b r x) = g r x from Classical.choose_spec (hg r x),
    show incl r (a r x) = f r x from Classical.choose_spec (hf r x)] at he
  exact he

private def negBall (r : ℚ≥0) (x : RationalNormBall M r) : RationalNormBall M r :=
  rationalNormBallMap (LinearIsometryEquiv.neg ℝ).toLinearIsometry r x

/-- Global negation is an automorphism of the rational Banach-ball model. -/
def negation : ContinuousLogic.Isomorphism (Balls M) (Balls M) where
  toEmbedding := standardRationalBanachBallEmbedding (LinearIsometryEquiv.neg ℝ).toLinearIsometry
  bijective r :=
    Function.Involutive.bijective (f := negBall r) fun x => Subtype.ext (neg_neg x.val)

omit [CompleteSpace M] in
theorem negation_val (r : ℚ≥0) (x : RationalNormBall M r) :
    (negation r x).val = -x.val := rfl

/-- Each automorphism restricts to one sign on the whole prime image. -/
theorem automorphism_on_prime (f : PrimeEmbedding M)
    (σ : ContinuousLogic.Isomorphism (Balls M) (Balls M)) :
    ∃ ε : Sign, ∀ r (x : RationalNormBall PrimeSpace r),
      (σ r (f r x)).val = ε.val • (f r x).val :=
  embeddings_agree_sign f ((ElementaryEmbedding.ofIsomorphism σ).comp f)

abbrev structureOf (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Structure.{0,0,0,u} language := standardRationalBanachBallStructure (E := E)

/-- Every point of the prime image has orbit consisting of its two signs. -/
theorem prime_orbit (f : PrimeEmbedding M) (r : ℚ≥0) (x : RationalNormBall PrimeSpace r) :
    automorphismOrbit (structureOf M) (fun _ => ∅) r (f r x) =
      {f r x, negation r (f r x)} := by
  ext y
  constructor
  · rintro ⟨σ, _, rfl⟩
    obtain ⟨ε,hε⟩ := automorphism_on_prime f σ
    rcases ε.property with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext (by rw [hε r x, h, one_smul])))
    · apply Set.mem_insert_of_mem
      exact Subtype.ext (by rw [hε r x, h, neg_one_smul]; rfl)
  · intro hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · let id : ContinuousLogic.Isomorphism (Balls M) (Balls M) :=
        ⟨standardRationalBanachBallEmbedding LinearIsometry.id, fun _ => Function.bijective_id⟩
      exact ⟨id, by simp [ContinuousLogic.Isomorphism.Fixes], rfl⟩
    · obtain rfl := hy
      exact ⟨negation, by simp [ContinuousLogic.Isomorphism.Fixes], rfl⟩

end
end YTheoryNIP.PrimeOrbits
