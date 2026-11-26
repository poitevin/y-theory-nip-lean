import YTheoryNIP.OrderBlockAlgebra
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! The topological semidirect product in `cor:order-blocks`. -/

namespace YTheoryNIP.OrderBlockAutomorphisms

open Filter Topology IndexBlocks SpectrumOrders
open OrderPresentation
open scoped YTheoryNIP.AutomorphismGroup

noncomputable section

universe u

variable {B : Type*} [LinearOrder B]

/-- The semidirect product carries the product topology of its two factors. -/
instance blockProductTopology : TopologicalSpace (BlockProduct B) :=
  TopologicalSpace.induced (fun p : BlockProduct B => (p.left,p.right)) inferInstance

omit [LinearOrder B] in
/-- A shift converges if its integer coordinate is eventually constant at each block. -/
theorem shifts_tendsto_iff {α : Type u} {l : Filter α} {p : α → Shifts B} {q : Shifts B} :
    Tendsto p l (𝓝 q) ↔ ∀ b, ∀ᶠ t in l, (p t).toAdd b = q.toAdd b := by
  change Tendsto (fun t => (p t).toAdd) l (𝓝 q.toAdd) ↔ _
  rw [tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure]

theorem blockProduct_tendsto_iff {α : Type u} {l : Filter α}
    {p : α → BlockProduct B} {q : BlockProduct B} :
    Tendsto p l (𝓝 q) ↔
      (∀ c, ∀ᶠ t in l, (p t).left.toAdd c = q.left.toAdd c) ∧
      (∀ b, ∀ᶠ t in l, (p t).right b = q.right b) := by
  let ev (p : BlockProduct B) : Shifts B × (B ≃o B) := (p.left,p.right)
  have hi : IsInducing ev := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff]
  exact ⟨fun h => ⟨shifts_tendsto_iff.mp h.fst_nhds,
    AutomorphismGroup.order_tendsto_iff.mp h.snd_nhds⟩,
    fun h => (shifts_tendsto_iff.mpr h.1).prodMk_nhds (AutomorphismGroup.order_tendsto_iff.mpr h.2)⟩

/-- The inverse-pullback action is jointly continuous in the two factor topologies. -/
theorem continuous_shiftAction :
    Continuous (fun p : (B ≃o B) × Shifts B => shiftAction B p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply shifts_tendsto_iff.mpr
  intro c
  have hσ : Continuous (fun q : (B ≃o B) × Shifts B => q.1⁻¹) := continuous_fst.inv
  have ha : Continuous (Prod.snd : (B ≃o B) × Shifts B → Shifts B) := continuous_snd
  filter_upwards [AutomorphismGroup.order_tendsto_iff.mp hσ.continuousAt.tendsto c,
    shifts_tendsto_iff.mp ha.continuousAt.tendsto (p.1.symm c)] with q hq hz
  change q.1.symm c = p.1.symm c at hq
  rw [shiftAction_apply, shiftAction_apply, hq]
  exact hz

/-- Convergence on the split order is exactly convergence of the two factors. -/
theorem assemble_tendsto_iff {α : Type u} {l : Filter α}
    {p : α → BlockProduct B} {q : BlockProduct B} :
    Tendsto (fun t => assemble B (p t)) l (𝓝 (assemble B q)) ↔ Tendsto p l (𝓝 q) := by
  rw [AutomorphismGroup.order_tendsto_iff, blockProduct_tendsto_iff]
  constructor
  · intro h
    have hzero (b : B) : ∀ᶠ t in l, (p t).right b = q.right b ∧
        (p t).left.toAdd ((p t).right b) = q.left.toAdd (q.right b) := by
      filter_upwards [h (atBlock B b 0)] with t ht
      rw [assemble_atBlock, assemble_atBlock, zero_add, zero_add] at ht
      exact (atBlock_eq_iff B).mp ht
    refine ⟨fun c => ?_, fun b => (hzero b).mono fun _ h => h.1⟩
    filter_upwards [hzero (q.right.symm c)] with t ht
    have he := (congrArg (p t).left.toAdd ht.1).symm.trans ht.2
    simpa only [OrderIso.apply_symm_apply] using he
  · rintro ⟨hs,ho⟩ x
    obtain ⟨x,rfl⟩ := toLex.surjective x
    cases x with
    | inl n => exact .of_forall fun _ => rfl
    | inr p' =>
      obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective p'
      filter_upwards [ho b, hs (q.right b)] with t ht ht'
      change assemble B (p t) (atBlock B b z) = assemble B q (atBlock B b z)
      rw [assemble_atBlock, assemble_atBlock, ht, ht']

/-- The topological group isomorphism for a split block order. -/
def splitGroupIso : BlockProduct B ≃ₜ* (SumOrder B ≃o SumOrder B) := by
  let e := splitMulEquiv B
  refine { toMulEquiv := e
           continuous_toFun := continuous_iff_continuousAt.mpr (fun a =>
             assemble_tendsto_iff.mpr (tendsto_id (x := 𝓝 a)))
           continuous_invFun := ?_ }
  rw [continuous_iff_continuousAt]
  intro a
  apply assemble_tendsto_iff.mp
  change Tendsto (fun x => e (e.symm x)) (𝓝 a) (𝓝 (e (e.symm a)))
  simpa only [e.apply_symm_apply] using (tendsto_id (x := 𝓝 a))

instance blockProductTopologicalGroup : IsTopologicalGroup (BlockProduct B) where
  continuous_mul := by
    let e := splitGroupIso (B := B)
    have h := e.continuous_invFun.comp
      ((e.continuous_toFun.comp continuous_fst).mul (e.continuous_toFun.comp continuous_snd))
    convert h using 1
    funext p
    exact (e.symm_apply_apply (p.1*p.2)).symm.trans (congrArg e.symm (e.map_mul p.1 p.2))
  continuous_inv := by
    let e := splitGroupIso (B := B)
    have h := e.continuous_invFun.comp e.continuous_toFun.inv
    convert h using 1
    funext p
    exact (e.symm_apply_apply p⁻¹).symm.trans (congrArg e.symm (e.map_inv p))

section Conjugation

variable {A C : Type*} [Preorder A] [Preorder C]

private def conjugate (e : A ≃o C) (f : A ≃o A) : C ≃o C :=
  e.symm.trans (f.trans e)

private theorem conjugate_symm (e : A ≃o C) (f : A ≃o A) :
    conjugate e.symm (conjugate e f) = f := by
  ext x
  change e.symm (e (f (e.symm (e x)))) = f x
  rw [e.symm_apply_apply, e.symm_apply_apply]

private theorem continuous_conjugate (e : A ≃o C) : Continuous (conjugate e) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply AutomorphismGroup.order_tendsto_iff.mpr
  intro c
  filter_upwards [AutomorphismGroup.order_tendsto_iff.mp
    (tendsto_id (x := 𝓝 f)) (e.symm c)] with g hg
  exact congrArg e hg

/-- Conjugation by an order isomorphism respects the pointwise group topologies. -/
def conjugation (e : A ≃o C) : (A ≃o A) ≃ₜ* (C ≃o C) where
  toFun := conjugate e
  invFun := conjugate e.symm
  left_inv := conjugate_symm e
  right_inv := conjugate_symm e.symm
  map_mul' f g := by
    ext x
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply]
  continuous_toFun := continuous_conjugate e
  continuous_invFun := continuous_conjugate e.symm

end Conjugation

variable {I : Type*} [LinearOrder I] [OrderBot I]

/-- The convex block coordinates given by the existing decomposition. -/
def coordinates (hI : ModelsNat I) : I ≃o OrderSum I := by
  letI := noMaxOfModelsNat hI
  letI := succOrderOfModelsNat hI
  exact IndexBlocks.decomposition fun _ ha => OrderPresentation.exists_predecessor hI ha

theorem coordinates_symm_atBlock (hI : ModelsNat I) (b : NoninitialBlocks I) (z : ℤ) :
    blockOf ((coordinates hI).symm (atBlock (NoninitialBlocks I) b z)) = b.val := by
  letI := noMaxOfModelsNat hI
  letI := succOrderOfModelsNat hI
  exact IndexBlocks.decomposition_symm_inr_block _ b z

theorem coordinates_symm_initial (hI : ModelsNat I) (n : ℕ) :
    blockOf ((coordinates hI).symm (initial (NoninitialBlocks I) n)) = blockOf (⊥ : I) := by
  letI := noMaxOfModelsNat hI
  letI := succOrderOfModelsNat hI
  exact IndexBlocks.decomposition_symm_inl_block _ n

/-- Choose an origin in each block by giving its integer coordinate in the
existing decomposition. Recenter those coordinates to make the origins zero. -/
def coordinatesAt (hI : ModelsNat I) (o : NoninitialBlocks I → ℤ) : I ≃o OrderSum I :=
  (coordinates hI).trans (assemble _ ⟨Multiplicative.ofAdd (fun b => -o b), 1⟩)

theorem coordinatesAt_origin (hI : ModelsNat I) (o : NoninitialBlocks I → ℤ)
    (b : NoninitialBlocks I) :
    coordinatesAt hI o ((coordinates hI).symm (atBlock _ b (o b))) = atBlock _ b 0 := by
  change assemble _ ⟨Multiplicative.ofAdd (fun b => -o b),1⟩
    (coordinates hI ((coordinates hI).symm (atBlock _ b (o b)))) = _
  rw [OrderIso.apply_symm_apply, assemble_atBlock]
  change atBlock _ b (o b + -o b) = atBlock _ b 0
  rw [add_neg_cancel]

/-- Every actual choice of origins is represented by an integer-coordinate family. -/
theorem exists_originCoordinates (hI : ModelsNat I) (origin : ∀ b : NoninitialBlocks I, Block b.val) :
    ∃ o : NoninitialBlocks I → ℤ, ∀ b,
      (coordinates hI).symm (atBlock _ b (o b)) = (origin b).val := by
  classical
  have h (b : NoninitialBlocks I) : ∃ z,
      (coordinates hI).symm (atBlock _ b z) = (origin b).val := by
    obtain ⟨x,hx⟩ := toLex.surjective (coordinates hI (origin b).val)
    have hx' : (coordinates hI).symm (toLex x) = (origin b).val :=
      (congrArg (coordinates hI).symm hx).trans ((coordinates hI).symm_apply_apply _)
    cases x with
    | inl n =>
      have hbad : blockOf (⊥ : I) = b.val := (coordinates_symm_initial hI n).symm.trans
        ((congrArg blockOf hx').trans (origin b).property)
      exact (b.property.ne hbad).elim
    | inr p =>
      obtain ⟨⟨c,z⟩,rfl⟩ := toLex.surjective p
      have hc : c = b := Subtype.ext
        ((coordinates_symm_atBlock hI c z).symm.trans ((congrArg blockOf hx').trans (origin b).property))
      subst c
      exact ⟨z,hx'⟩
  exact ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

/-- Corollary `cor:order-blocks`, with a specified choice of origin in every block. -/
def cor_order_blocks_at (hI : ModelsNat I) (o : NoninitialBlocks I → ℤ) :
    (I ≃o I) ≃ₜ* BlockProduct (NoninitialBlocks I) :=
  (conjugation (coordinatesAt hI o)).trans splitGroupIso.symm

/-- The same decomposition with the origins supplied by the convex-block coordinates. -/
def cor_order_blocks (hI : ModelsNat I) :
    (I ≃o I) ≃ₜ* BlockProduct (NoninitialBlocks I) :=
  (conjugation (coordinates hI)).trans splitGroupIso.symm

theorem cor_order_blocks_at_symm_apply (hI : ModelsNat I) (o : NoninitialBlocks I → ℤ)
    (p : BlockProduct (NoninitialBlocks I)) (b : NoninitialBlocks I) (z : ℤ) :
    coordinatesAt hI o ((cor_order_blocks_at hI o).symm p
      ((coordinatesAt hI o).symm (atBlock _ b z))) =
      atBlock _ (p.right b) (z + p.left.toAdd (p.right b)) := by
  let e := coordinatesAt hI o
  change e (e.symm (assemble _ p (e (e.symm (atBlock _ b z))))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply, assemble_atBlock]

theorem cor_order_blocks_symm_apply (hI : ModelsNat I)
    (p : BlockProduct (NoninitialBlocks I)) (b : NoninitialBlocks I) (z : ℤ) :
    coordinates hI ((cor_order_blocks hI).symm p
      ((coordinates hI).symm (atBlock _ b z))) =
      atBlock _ (p.right b) (z + p.left.toAdd (p.right b)) := by
  let e := coordinates hI
  change e (e.symm (assemble _ p (e (e.symm (atBlock _ b z))))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply, assemble_atBlock]

/-- The order factor is exactly the map induced on the noninitial finite-interval blocks. -/
theorem cor_order_blocks_order (hI : ModelsNat I) (g : I ≃o I) :
    ((cor_order_blocks hI) g).right = noninitialBlocksCongr g := by
  apply OrderIso.ext
  funext b
  let p := (cor_order_blocks hI) g
  have h := cor_order_blocks_symm_apply hI p b 0
  rw [show (cor_order_blocks hI).symm p = g from (cor_order_blocks hI).symm_apply_apply g] at h
  have hx := congrArg (coordinates hI).symm h
  rw [(coordinates hI).symm_apply_apply] at hx
  have hb := congrArg blockOf hx
  rw [coordinates_symm_atBlock, ← blockOrderCongr_apply, coordinates_symm_atBlock] at hb
  exact Subtype.ext hb.symm

end
end YTheoryNIP.OrderBlockAutomorphisms
