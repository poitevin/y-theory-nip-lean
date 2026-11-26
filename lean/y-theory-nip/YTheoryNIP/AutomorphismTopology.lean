import YTheoryNIP.EmbeddingNormalForm

/-! Pointwise topologies on the groups in the automorphism-group corollary. -/

namespace YTheoryNIP.AutomorphismGroup

open Filter Topology EmbeddingNormalForm

noncomputable section

universe u v

/-- A copy of an index type with the discrete topology. -/
def DiscreteIndex (I : Type u) := I

instance (I : Type u) : TopologicalSpace (DiscreteIndex I) := ⊥

instance (I : Type u) : DiscreteTopology (DiscreteIndex I) := ⟨rfl⟩

scoped instance signGroup : Group Sign where
  one := ⟨1, Or.inl rfl⟩
  mul a b := ⟨a.val * b.val, by
    rcases a.property with h | h <;> rcases b.property with h' | h' <;> norm_num [h,h']⟩
  inv a := a
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (by
    change a.val * a.val = 1
    rcases a.property with h | h <;> norm_num [h])

theorem sign_mul_val (a b : Sign) : (a * b).val = a.val * b.val := rfl

scoped instance signTopology : TopologicalSpace Sign := ⊥

scoped instance signDiscrete : DiscreteTopology Sign := ⟨rfl⟩

scoped instance signTopologicalGroup : IsTopologicalGroup Sign where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

scoped instance orderGroup (I : Type u) [Preorder I] : Group (I ≃o I) where
  one := OrderIso.refl I
  mul a b := b.trans a
  inv := OrderIso.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel e := by ext i; exact e.symm_apply_apply i

/-- Pointwise convergence with the discrete topology on the index set. -/
scoped instance orderTopology (I : Type u) [Preorder I] : TopologicalSpace (I ≃o I) :=
  @TopologicalSpace.induced (I ≃o I) (I → DiscreteIndex I) (fun g i => g i) inferInstance

theorem order_tendsto_iff {I : Type u} [Preorder I] {α : Type v} {l : Filter α}
    {f : α → (I ≃o I)} {g : I ≃o I} :
    Tendsto f l (𝓝 g) ↔ ∀ i, ∀ᶠ x in l, f x i = g i := by
  let ev (h : I ≃o I) (i : I) : DiscreteIndex I := h i
  have hi : IsInducing ev := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure]
  rfl

scoped instance orderTopologicalGroup (I : Type u) [Preorder I] : IsTopologicalGroup (I ≃o I) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    intro ⟨a,b⟩
    apply order_tendsto_iff.mpr
    intro i
    have hl := order_tendsto_iff.mp
      (show ContinuousAt (Prod.fst : (I ≃o I) × (I ≃o I) → (I ≃o I)) (a,b) from
        continuous_fst.continuousAt).tendsto (b i)
    have hr := order_tendsto_iff.mp
      (show ContinuousAt (Prod.snd : (I ≃o I) × (I ≃o I) → (I ≃o I)) (a,b) from
        continuous_snd.continuousAt).tendsto i
    filter_upwards [hl,hr] with x hx hy
    change x.1 (x.2 i) = a (b i)
    rw [hy]
    exact hx
  continuous_inv := by
    rw [continuous_iff_continuousAt]
    intro a
    apply order_tendsto_iff.mpr
    intro i
    filter_upwards [order_tendsto_iff.mp (tendsto_id (x := 𝓝 a)) (a.symm i)] with x hx
    change x.symm i = a.symm i
    apply x.injective
    exact (x.apply_symm_apply i).trans (hx.trans (a.apply_symm_apply i)).symm

/-- Pointwise convergence in the norm, also called the strong operator topology
on the group of linear isometries. -/
scoped instance linearTopology (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (E ≃ₗᵢ[ℝ] E) :=
  TopologicalSpace.induced (fun g : E ≃ₗᵢ[ℝ] E => fun x : E => g x) inferInstance

theorem linear_tendsto_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type v} {l : Filter α} {f : α → (E ≃ₗᵢ[ℝ] E)} {g : E ≃ₗᵢ[ℝ] E} :
    Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)) := by
  let ev (h : E ≃ₗᵢ[ℝ] E) (x : E) := h x
  have hi : IsInducing ev := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff]
  exact tendsto_pi_nhds

scoped instance linearTopologicalGroup (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTopologicalGroup (E ≃ₗᵢ[ℝ] E) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    intro ⟨a,b⟩
    apply linear_tendsto_iff.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let G := E ≃ₗᵢ[ℝ] E
    have hl := linear_tendsto_iff.mp
      (show ContinuousAt (Prod.fst : G × G → G) (a,b) from continuous_fst.continuousAt).tendsto (b x)
    have hr := linear_tendsto_iff.mp
      (show ContinuousAt (Prod.snd : G × G → G) (a,b) from continuous_snd.continuousAt).tendsto x
    filter_upwards [Metric.tendsto_nhds.mp hl (ε/2) (by positivity),
      Metric.tendsto_nhds.mp hr (ε/2) (by positivity)] with p hp hq
    change dist (p.1 (b x)) (a (b x)) < ε/2 at hp
    change dist (p.2 x) (b x) < ε/2 at hq
    change dist (p.1 (p.2 x)) (a (b x)) < ε
    calc
      _ ≤ dist (p.1 (p.2 x)) (p.1 (b x)) + dist (p.1 (b x)) (a (b x)) := dist_triangle _ _ _
      _ = dist (p.2 x) (b x) + dist (p.1 (b x)) (a (b x)) := by rw [p.1.isometry.dist_eq]
      _ < ε := by linarith
  continuous_inv := by
    rw [continuous_iff_continuousAt]
    intro a
    apply linear_tendsto_iff.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := linear_tendsto_iff.mp (tendsto_id (x := 𝓝 a)) (a.symm x)
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with b hb
    change dist (b.symm x) (a.symm x) < ε
    rw [← b.isometry.dist_eq, b.apply_symm_apply, dist_comm]
    simpa only [a.apply_symm_apply] using hb

end
end YTheoryNIP.AutomorphismGroup
