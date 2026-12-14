import YTheoryNIP.OrderInterpretation
import YTheoryNIP.RecoveredBanach
import YTheoryNIP.BanachBallPower
import YTheoryNIP.HilbertDimension

/-! The interpreted order and the Hilbert kernel are invariants of Banach isometry. -/

namespace YTheoryNIP.StepFour

open FirstOrder ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open OrderRelativization
open scoped NNReal FirstOrder

noncomputable section

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (hE : Theory.Models theoryY (banachModel E)) (hF : Theory.Models theoryY (banachModel F))

include hE hF in
omit [CompleteSpace E] [CompleteSpace F] in
theorem recover_map (e : E ≃ₗᵢ[ℝ] F) (k : Quantity) (x : E) :
    recover k (e x) = recover k x := by
  obtain ⟨R, hR, hx⟩ := existsBall x
  let a : RationalNormBall E R := ⟨x, hx⟩
  let b : RationalNormBall F R := ⟨e x, by simpa only [e.norm_map] using hx⟩
  have he := (BanachBallPower.ballElementaryOfEquiv e).map_formula (k.formula R) (fun _ => a)
  have hh := congrArg (fun v : TruthValue => (v : ℝ)) he
  change ((k.formula R).realize (banachModel E) (fun _ => a) : ℝ) =
    ((k.formula R).realize (banachModel F) (fun _ => b) : ℝ) at hh
  rw [quantity_eval _ _ hE R hR a, quantity_eval _ _ hF R hR b,
    ← recover_eq_ball k hE hR a, ← recover_eq_ball k hF hR b] at hh
  exact (div_left_inj' (by positivity : (R : ℝ) + 1 ≠ 0)).mp hh.symm

def kernel : Submodule ℝ (HilbertCarrier E hE) where
  carrier := {x | recover .seminorm x.val = 0}
  zero_mem' := recover_zero .seminorm hE
  add_mem' {x y} hx hy := by
    apply le_antisymm _ (recover_nonneg .seminorm _)
    change recover .seminorm (x.val + y.val) ≤ 0
    exact (recover_triangle .seminorm hE _ _).trans (by rw [show recover .seminorm x.val = 0 from hx,
      show recover .seminorm y.val = 0 from hy, add_zero])
  smul_mem' r x hx := by
    change recover .seminorm (r • x.val) = 0
    rw [recover_smul .seminorm hE, show recover .seminorm x.val = 0 from hx, mul_zero]

omit [CompleteSpace E] in
theorem kernel_closed : IsClosed (kernel hE : Set (HilbertCarrier E hE)) :=
  isClosed_eq ((recover_continuous .seminorm hE).comp
    (HilbertCarrier.continuousLinearEquiv (hE := hE)).continuous) continuous_const

theorem kernelComplete : CompleteSpace (kernel hE) := (kernel_closed hE).completeSpace_coe

/-- The Hilbert-basis cardinal of the closed intrinsic kernel. -/
def kernelDimension : Cardinal.{u} :=
  @HilbertDimension.dimension (kernel hE) _ _ (kernelComplete hE)

/-- Separability of the intrinsic kernel in the complete model of Theorem 3.9. -/
theorem kernel_separable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : Theory.Models theoryY (banachModel E)) [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (kernel hE) := by
  let e := HilbertCarrier.continuousLinearEquiv (hE := hE)
  letI : TopologicalSpace.SeparableSpace (HilbertCarrier E hE) :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  exact Topology.IsEmbedding.subtypeVal.separableSpace

omit [CompleteSpace E] in
theorem kernel_norm (x : kernel hE) : ‖x.val.val‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖x.val.val‖ ^ 2 = recover .hilbert x.val.val ^ 2
  simpa only [show recover .seminorm x.val.val = 0 from x.property, zero_pow (by decide : 2 ≠ 0), add_zero]
    using recover_decomposition hE x.val.val

private def hilbertIso (e : E ≃ₗᵢ[ℝ] F) : HilbertCarrier E hE ≃ₗᵢ[ℝ] HilbertCarrier F hF where
  toLinearEquiv := (HilbertCarrier.continuousLinearEquiv (hE := hE)).toLinearEquiv.trans
    (e.toLinearEquiv.trans (HilbertCarrier.continuousLinearEquiv (hE := hF)).toLinearEquiv.symm)
  norm_map' x := recover_map hE hF e .hilbert x.val

/-- A surjective linear Banach isometry restricts to a Hilbert isometry on the intrinsic kernels. -/
def kernelIso (e : E ≃ₗᵢ[ℝ] F) : kernel hE ≃ₗᵢ[ℝ] kernel hF := by
  let g := hilbertIso hE hF e
  have hm : (kernel hE).map g.toLinearEquiv.toLinearMap = kernel hF := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (recover_map hE hF e .seminorm x.val).trans hx
    · intro hy
      refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      exact (recover_map hF hE e.symm .seminorm y.val).trans hy
  exact (LinearIsometryEquiv.submoduleMap (kernel hE) g).trans (LinearIsometryEquiv.ofEq _ _ hm)

variable {A B : Type*} [CellGraph.language.Structure A] [CellGraph.language.Structure B]

/-- The parameter-free first row and its strict order are invariant under graph isomorphism. -/
def rowIso (e : A ≃[CellGraph.language] B) : Row A ≃[orderLanguage] Row B where
  toEquiv := e.toEquiv.subtypeEquiv (fun x => by
    have h := e.toElementaryEmbedding.map_formula CellGraph.thetaFirstRow ![x]
    have he : e.toElementaryEmbedding ∘ (![x] : Fin 1 → A) = ![e.toEquiv x] := by
      funext i
      fin_cases i
      rfl
    rw [he] at h
    exact h.symm)
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    have h := e.toElementaryEmbedding.map_formula CellGraph.thetaEarlier ![(a 0).val, (a 1).val]
    have he : e.toElementaryEmbedding ∘ ![(a 0).val, (a 1).val] =
        ![e.toEquiv (a 0).val, e.toEquiv (a 1).val] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h

abbrev banachInterpretation (h : Theory.Models theoryY (banachModel E)) :=
  SecondBallModel.ofBanach E h

/-- A surjective linear Banach isometry induces an isomorphism of the interpreted orders. -/
def interpretedOrderIso (e : E ≃ₗᵢ[ℝ] F) :
    InterpretedOrder (banachInterpretation hE) ≃[orderLanguage]
      InterpretedOrder (banachInterpretation hF) := by
  let f := quotientElementaryEmbedding (M := banachInterpretation hE)
    (N := banachInterpretation hF) (BanachBallPower.ballElementaryOfEquiv e)
  let g := quotientElementaryEmbedding (M := banachInterpretation hF)
    (N := banachInterpretation hE) (BanachBallPower.ballElementaryOfEquiv e.symm)
  have hfg : Function.RightInverse g f := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      apply congrArg (classOfEdge (banachInterpretation hF))
      apply Subtype.ext
      apply Subtype.ext
      exact e.apply_symm_apply ((x.val : RationalNormBall F 2).val)
  apply rowIso
  exact { toEquiv := Equiv.ofBijective f ⟨f.injective, hfg.surjective⟩
          map_fun' := fun s => nomatch s
          map_rel' := fun r a => f.map_rel r a }

end
end YTheoryNIP.StepFour
