import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Tuples in one real Hilbert space with equal Gram matrices are conjugate by
a surjective linear isometry, without changing the ambient space. -/

namespace YTheoryNIP

open scoped RealInnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization recovers the real inner product from three norm values. -/
theorem inner_eq_of_norm_add {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {a b : H} {c d : K} (ha : ‖a‖ = ‖c‖) (hb : ‖b‖ = ‖d‖)
    (hab : ‖a+b‖ = ‖c+d‖) : ⟪a,b⟫ = ⟪c,d⟫ := by
  have hh := congrArg (fun v : ℝ => v ^ 2) hab
  change ‖a+b‖ ^ 2 = ‖c+d‖ ^ 2 at hh
  rw [norm_add_sq_real,norm_add_sq_real,ha,hb] at hh
  linarith

private def move (x y : H) : H ≃ₗᵢ[ℝ] H :=
  (Submodule.reflection (ℝ ∙ (x-y))).trans (LinearIsometryEquiv.neg ℝ)

private theorem move_apply (x y z : H) :
    move x y z = z - (2 * (⟪x-y,z⟫ / ‖x-y‖ ^ 2)) • (x-y) := by
  change -(Submodule.reflection (ℝ ∙ (x-y)) z) = _
  rw [Submodule.reflection_singleton_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

private theorem move_fix {x y z : H} (h : ⟪x,z⟫ = ⟪y,z⟫) : move x y z = z := by
  rw [move_apply, inner_sub_left, h, sub_self, zero_div, mul_zero, zero_smul, sub_zero]

private theorem move_send {x y : H} (h : ⟪x,x⟫ = ⟪y,y⟫) : move x y x = y := by
  by_cases he : x = y
  · subst y
    exact move_fix rfl
  have hn : ‖x-y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
  have hc : 2 * ⟪x-y,x⟫ = ‖x-y‖ ^ 2 := by
    rw [inner_sub_left, norm_sub_sq_real, real_inner_comm y x,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
    ring
  rw [move_apply, ← mul_div_assoc, hc, div_self hn, one_smul]
  abel

/-- Match a finite tuple by composing reflections, fixing the vectors
that have already been matched at each step. -/
theorem exists_linearIsometryEquiv_of_gram_eq {n : ℕ} (a b : Fin n → H)
    (h : ∀ i j, ⟪a i,a j⟫ = ⟪b i,b j⟫) :
    ∃ e : H ≃ₗᵢ[ℝ] H, ∀ i, e (a i) = b i := by
  induction n with
  | zero => exact ⟨LinearIsometryEquiv.refl ℝ H, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun i j => h i.castSucc j.castSucc)
    let x := e (a (Fin.last n))
    let y := b (Fin.last n)
    refine ⟨e.trans (move x y), fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · change move x y x = y
      apply move_send
      dsimp [x,y]
      rw [LinearIsometryEquiv.inner_map_map]
      exact h _ _
    · change move x y (e (a j.castSucc)) = b j.castSucc
      rw [he]
      apply move_fix
      dsimp [x,y]
      rw [← he j, LinearIsometryEquiv.inner_map_map, he j]
      exact h _ _

end
end YTheoryNIP
