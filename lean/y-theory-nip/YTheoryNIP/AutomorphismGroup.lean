import YTheoryNIP.AutomorphismAlgebra
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Algebra.Group.TransferInstance

/-! The topological group isomorphism of `cor:automorphism-group`. -/

namespace YTheoryNIP.AutomorphismGroup

open NormFormula OmittedColumn HilbertCoordinates EmbeddingNormalForm
open ElementaryCoordinateEmbedding OrderPresentation Filter Topology
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal RealInnerProductSpace

noncomputable section

universe u

variable {I K : Type*} [LinearOrder I] [OrderBot I]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def signedRow (a : Sign) (i : I) : Space I := a.val • row i

private theorem sign_abs (a : Sign) : |a.val| = 1 := by
  rcases a.property with h | h <;> norm_num [h]

theorem signedRow_dist_sq (a b : Sign) (i j : I) :
    dist (signedRow a i) (signedRow b j) ^ 2 =
      2 - 2 * (if i = j then a.val * b.val else 0) := by
  classical
  have hn (i : I) : ‖row (J := Columns I) i‖ = 1 :=
    (coordinates_orthonormal I (Columns I)).norm_eq_one (.inl i)
  have hinner : ⟪row (J := Columns I) i, row j⟫ = if i = j then 1 else 0 := by
    rw [inner_row]
    exact unit_apply i j
  rw [dist_eq_norm, norm_sub_sq_real]
  simp only [signedRow, norm_smul, Real.norm_eq_abs, sign_abs, hn, one_mul,
    real_inner_smul_left, real_inner_smul_right, hinner]
  split_ifs <;> ring

theorem signedRow_dist_of_ne (a b : Sign) {i j : I} (h : i ≠ j) :
    dist (signedRow a i) (signedRow b j) = Real.sqrt 2 := by
  classical
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [signedRow_dist_sq, if_neg h, mul_zero, sub_zero, Real.sq_sqrt (by norm_num)]

theorem signedRow_dist_of_opposite {a b : Sign} (h : a ≠ b) (i : I) :
    dist (signedRow a i) (signedRow b i) = 2 := by
  classical
  have hm : a.val * b.val = -1 := by
    rcases a.property with ha | ha <;> rcases b.property with hb | hb
    · exact (h (Subtype.ext (ha.trans hb.symm))).elim
    · norm_num [ha,hb]
    · norm_num [ha,hb]
    · exact (h (Subtype.ext (ha.trans hb.symm))).elim
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [signedRow_dist_sq, if_pos rfl, hm]
  norm_num

private theorem signedRow_eq_of_dist_lt {a b : Sign} {i j : I}
    (h : dist (signedRow a i) (signedRow b j) < 1) : a = b ∧ i = j := by
  have hij : i = j := by
    by_contra hne
    rw [signedRow_dist_of_ne a b hne] at h
    have he := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  subst j
  refine ⟨?_,rfl⟩
  by_contra hne
  rw [signedRow_dist_of_opposite hne] at h
  norm_num at h

private theorem coordinate_eventually_eq {α : Type u} {l : Filter α}
    (a : α → (I ≃o I)) (b : I ≃o I) (h : ∀ i, ∀ᶠ t in l, a t i = b i)
    {z : Space I} (hz : z ∈ Submodule.span ℝ (Set.range (Sum.elim (row : I → Space I) col))) :
    ∀ᶠ t in l, coordinateMap (orderElementary (a t)) z = coordinateMap (orderElementary b) z := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    rcases i with i | j
    · filter_upwards [h i] with t ht
      change coordinateMap (orderElementary (a t)) (row i) = coordinateMap (orderElementary b) (row i)
      rw [coordinateMap_row, coordinateMap_row]
      exact congrArg row ht
    · filter_upwards [h j.val] with t ht
      change coordinateMap (orderElementary (a t)) (col j) = coordinateMap (orderElementary b) (col j)
      rw [coordinateMap_col, coordinateMap_col]
      exact congrArg col (Subtype.ext ht)
  · exact .of_forall fun t => by rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    filter_upwards [hx,hy] with t ht ht'
    rw [map_add, map_add, ht, ht']
  · intro c x _ hx
    filter_upwards [hx] with t ht
    rw [map_smul, map_smul, ht]

private theorem coordinate_tendsto {α : Type u} {l : Filter α}
    (a : α → (I ≃o I)) (b : I ≃o I) (h : ∀ i, ∀ᶠ t in l, a t i = b i) (z : Space I) :
    Tendsto (fun t => coordinateMap (orderElementary (a t)) z) l
      (𝓝 (coordinateMap (orderElementary b) z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := coordinateAxes_dense (I := I)
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.mp (hd z) (ε/2) (by positivity)
  filter_upwards [coordinate_eventually_eq a b h hw] with t ht
  let f := coordinateMap (orderElementary (a t))
  let g := coordinateMap (orderElementary b)
  change dist (f z) (g z) < ε
  change f w = g w at ht
  calc
    _ ≤ dist (f z) (f w) + dist (f w) (g z) := dist_triangle _ _ _
    _ = dist z w + dist w z := by rw [f.isometry.dist_eq, ht, g.isometry.dist_eq]
    _ < ε := by rw [dist_comm w z]; linarith

variable [NoMaxOrder I] [Countable I] [SuccOrder I]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

private theorem assemble_tendsto {α : Type u} {l : Filter α}
    (hI : ModelsNat I) {a : α → Factors I K} {b : Factors I K}
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun t => assemble hI (a t)) l (𝓝 (assemble hI b)) := by
  apply linear_tendsto_iff.mpr
  intro x
  have hε : Tendsto (fun t => (a t).1.val) l (𝓝 b.1.val) :=
    ((continuous_of_discreteTopology : Continuous (fun s : Sign => s.val)).continuousAt.tendsto)
      |>.comp h.fst_nhds
  have hO := order_tendsto_iff.mp h.snd_nhds.fst_nhds
  have hK := linear_tendsto_iff.mp h.snd_nhds.snd_nhds x.val.snd
  have hz := hε.smul (coordinate_tendsto _ _ hO x.val.fst)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space I) K).symm
  let F := (hilbertEquiv I K).symm
  have htotal := (F.continuous.comp e.continuous).continuousAt.tendsto.comp
    (hz.prodMk_nhds hK)
  have hx (p : Factors I K) :
      assemble hI p x = F (e (p.1.val • coordinateMap (orderElementary p.2.1) x.val.fst,
        p.2.2 x.val.snd)) := by
    have h := assemble_apply hI p x.val.fst x.val.snd
    exact F.symm.injective h
  change Tendsto (fun t => F (e ((a t).1.val • coordinateMap
    (orderElementary (a t).2.1) x.val.fst, (a t).2.2 x.val.snd))) l
    (𝓝 (F (e (b.1.val • coordinateMap (orderElementary b.2.1) x.val.fst,
      b.2.2 x.val.snd)))) at htotal
  rw [show (fun t => F (e ((a t).1.val • coordinateMap
    (orderElementary (a t).2.1) x.val.fst, (a t).2.2 x.val.snd))) =
      (fun t => assemble hI (a t) x) from funext (fun t => (hx (a t)).symm), ← hx b] at htotal
  exact htotal

private theorem tendsto_of_assemble {α : Type u} {l : Filter α}
    (hI : ModelsNat I) {a : α → Factors I K} {b : Factors I K}
    (h : Tendsto (fun t => assemble hI (a t)) l (𝓝 (assemble hI b))) :
    Tendsto a l (𝓝 b) := by
  have ht := linear_tendsto_iff.mp h
  have hr (i : I) : ∀ᶠ t in l, (a t).1 = b.1 ∧ (a t).2.1 i = b.2.1 i := by
    let x : BanachSum I K := ⟨WithLp.toLp 2 (row i,0)⟩
    let p := (WithLp.fstL 2 ℝ (Space I) K).comp (hilbertEquiv I K).toContinuousLinearMap
    have he (f : Factors I K) :
        p (assemble hI f x) = signedRow f.1 (f.2.1 i) := by
      have hv := assemble_apply hI f (row i) 0
      change (assemble hI f x).val.fst = _
      rw [hv, coordinateMap_row]
      rfl
    have heval := (p.continuous.continuousAt.tendsto).comp (ht x)
    have hrow : Tendsto (fun t => signedRow (a t).1 ((a t).2.1 i)) l
        (𝓝 (signedRow b.1 (b.2.1 i))) := by
      change Tendsto (fun t => p (assemble hI (a t) x)) l (𝓝 (p (assemble hI b x))) at heval
      rw [show (fun t => p (assemble hI (a t) x)) = (fun t => signedRow (a t).1 ((a t).2.1 i))
        from funext (fun t => he (a t)), he b] at heval
      exact heval
    filter_upwards [Metric.tendsto_nhds.mp hrow 1 zero_lt_one] with t hd
    exact signedRow_eq_of_dist_lt hd
  have hε : Tendsto (fun t => (a t).1) l (𝓝 b.1) := by
    rw [nhds_discrete, tendsto_pure]
    exact (hr ⊥).mono fun _ h => h.1
  have hO : Tendsto (fun t => (a t).2.1) l (𝓝 b.2.1) :=
    order_tendsto_iff.mpr fun i => (hr i).mono fun _ h => h.2
  have hK : Tendsto (fun t => (a t).2.2) l (𝓝 b.2.2) := by
    apply linear_tendsto_iff.mpr
    intro k
    let x : BanachSum I K := ⟨WithLp.toLp 2 (0,k)⟩
    let p := (WithLp.sndL 2 ℝ (Space I) K).comp (hilbertEquiv I K).toContinuousLinearMap
    have he (f : Factors I K) : p (assemble hI f x) = f.2.2 k :=
      congrArg WithLp.snd (assemble_apply hI f 0 k)
    have heval := (p.continuous.continuousAt.tendsto).comp (ht x)
    change Tendsto (fun t => p (assemble hI (a t) x)) l (𝓝 (p (assemble hI b x))) at heval
    rw [show (fun t => p (assemble hI (a t) x)) = (fun t => (a t).2.2 k)
      from funext (fun t => he (a t)), he b] at heval
    exact heval
  exact hε.prodMk_nhds (hO.prodMk_nhds hK)

/-- Convergence of Banach automorphisms is exactly convergence of their three factors. -/
theorem assemble_tendsto_iff {α : Type u} {l : Filter α}
    (hI : ModelsNat I) {a : α → Factors I K} {b : Factors I K} :
    Tendsto (fun t => assemble hI (a t)) l (𝓝 (assemble hI b)) ↔ Tendsto a l (𝓝 b) :=
  ⟨tendsto_of_assemble hI, assemble_tendsto hI⟩

/-- The topological group isomorphism, in the direction of the displayed decomposition. -/
def automorphismGroupIso (hI : ModelsNat I) :
    (BanachSum I K ≃ₗᵢ[ℝ] BanachSum I K) ≃ₜ* Factors I K := by
  let e := automorphismMulEquiv (K := K) hI
  refine { toMulEquiv := e.symm
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · rw [continuous_iff_continuousAt]
    intro g
    apply tendsto_of_assemble hI
    change Tendsto (fun x => e (e.symm x)) (𝓝 g) (𝓝 (e (e.symm g)))
    simpa only [e.apply_symm_apply] using (tendsto_id (x := 𝓝 g))
  · rw [continuous_iff_continuousAt]
    intro a
    exact assemble_tendsto hI (tendsto_id (x := 𝓝 a))

section LogicalAutomorphisms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Automorphisms of the actual rational Banach-ball structure. -/
abbrev BallAut (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLogic.Isomorphism (banachModel.{u,0} E) (banachModel.{u,0} E)

scoped instance ballGroup (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Group (BallAut E) :=
  (ballAutomorphismEquiv (E := E)).symm.group

/-- This topology is induced by evaluation on every point of every closed rational ball. -/
scoped instance ballTopology (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (BallAut E) :=
  TopologicalSpace.induced (fun σ : BallAut E => fun p : Σ r, RationalNormBall E r => σ p.1 p.2)
    inferInstance

theorem ball_tendsto_iff {α : Type*} {l : Filter α} {a : α → BallAut E} {b : BallAut E} :
    Tendsto a l (𝓝 b) ↔ ∀ r (x : RationalNormBall E r),
      Tendsto (fun t => a t r x) l (𝓝 (b r x)) := by
  let ev (σ : BallAut E) (p : Σ r, RationalNormBall E r) := σ p.1 p.2
  have hi : IsInducing ev := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h r x => h ⟨r,x⟩, fun h p => h p.1 p.2⟩

theorem ballAutomorphism_tendsto_iff {α : Type*} {l : Filter α}
    {a : α → (E ≃ₗᵢ[ℝ] E)} {b : E ≃ₗᵢ[ℝ] E} :
    Tendsto (fun t => ballAutomorphism (a t)) l (𝓝 (ballAutomorphism b)) ↔ Tendsto a l (𝓝 b) := by
  rw [ball_tendsto_iff, linear_tendsto_iff]
  constructor
  · intro h x
    obtain ⟨r,_,hx⟩ := existsBall x
    exact tendsto_subtype_rng.mp (h r ⟨x,hx⟩)
  · intro h r x
    exact tendsto_subtype_rng.mpr (h x.val)

/-- The rational-ball automorphism presentation and the Banach-isometry presentation
have the same pointwise topology and composition. -/
def ballAutomorphismGroupIso : (E ≃ₗᵢ[ℝ] E) ≃ₜ* BallAut E where
  toEquiv := ballAutomorphismEquiv
  map_mul' a b := by
    change ballAutomorphismEquiv (a*b) = ballAutomorphismEquiv
      (ballAutomorphismEquiv.symm (ballAutomorphismEquiv a) *
        ballAutomorphismEquiv.symm (ballAutomorphismEquiv b))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  continuous_toFun := continuous_iff_continuousAt.mpr fun a =>
    ballAutomorphism_tendsto_iff.mpr (tendsto_id (x := 𝓝 a))
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro a
    apply ballAutomorphism_tendsto_iff.mp
    change Tendsto (fun x => ballAutomorphismEquiv (ballAutomorphismEquiv.symm x)) (𝓝 a)
      (𝓝 (ballAutomorphismEquiv (ballAutomorphismEquiv.symm a)))
    simp only [Equiv.apply_symm_apply]
    exact tendsto_id

theorem ball_mul_apply (a b : BallAut E) (r : ℚ≥0) (x : RationalNormBall E r) :
    (a*b) r x = a r (b r x) := by
  let e := ballAutomorphismGroupIso (E := E)
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  have h : e a * e b = e (a*b) := (e.map_mul a b).symm
  rw [h]
  exact ballAutomorphism_mul_apply a b r x

scoped instance ballTopologicalGroup (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTopologicalGroup (BallAut E) where
  continuous_mul := by
    let e := ballAutomorphismGroupIso (E := E)
    have h := e.continuous_toFun.comp
      ((e.continuous_invFun.comp continuous_fst).mul (e.continuous_invFun.comp continuous_snd))
    exact h
  continuous_inv := by
    let e := ballAutomorphismGroupIso (E := E)
    have h := e.continuous_toFun.comp e.continuous_invFun.inv
    exact h

end LogicalAutomorphisms

/-- Corollary `cor:automorphism-group`, for automorphisms of the actual rational-ball model. -/
def cor_automorphism_group (hI : ModelsNat I) :
    BallAut (BanachSum I K) ≃ₜ* Factors I K :=
  (ballAutomorphismGroupIso (E := BanachSum I K)).symm.trans (automorphismGroupIso hI)

/-- The inverse of the decomposition acts by the prescribed normal form on every ball. -/
theorem cor_automorphism_group_symm_apply (hI : ModelsNat I) (a : Factors I K)
    (r : ℚ≥0) (x : RationalNormBall (BanachSum I K) r) :
    (((cor_automorphism_group hI).symm a) r x).val.val =
      WithLp.toLp 2 (a.1.val • coordinateMap (orderElementary a.2.1) x.val.val.fst,
        a.2.2 x.val.val.snd) :=
  assemble_apply hI a x.val.val.fst x.val.val.snd

end
end YTheoryNIP.AutomorphismGroup
