import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.SuccPred.Basic
import YTheoryNIP.OrderRelativization

/-! The order of index germs along the same ultrafilter as the Banach power. -/

namespace YTheoryNIP.StepOne

open Filter FirstOrder
open scoped FirstOrder

noncomputable section

abbrev Index {Ω : Type*} (U : Ultrafilter Ω) := Germ (U : Filter Ω) ℕ

variable {Ω : Type*} (U : Ultrafilter Ω)

instance indexLinearOrder : LinearOrder (Index U) where
  __ := (inferInstance : PartialOrder (Index U))
  le_total a b := Germ.inductionOn₂ a b fun i j =>
    U.eventually_or.mp (.of_forall (fun w => le_total (i w) (j w)))
  toDecidableLE := Classical.decRel _
  min := fun a b => @ite _ (a ≤ b) (Classical.propDecidable _) a b
  max := fun a b => @ite _ (a ≤ b) (Classical.propDecidable _) b a

theorem index_lt_iff (i j : Ω → ℕ) :
    (i : Index U) < (j : Index U) ↔ ∀ᶠ w in U, i w < j w := by
  rw [lt_iff_not_ge, Germ.coe_le]
  change (¬ (∀ᶠ w in (U : Filter Ω), j w ≤ i w)) ↔ _
  rw [← U.eventually_not]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ => lt_iff_not_ge.symm)

instance indexSuccOrder : SuccOrder (Index U) where
  succ := Germ.map Nat.succ
  le_succ a := Germ.inductionOn a fun i => .of_forall fun _ => Nat.le_succ _
  max_of_succ_le := by
    intro a h
    revert h
    refine Germ.inductionOn a fun i hi => ?_
    exact ((show ∀ᶠ w in U, (i w).succ ≤ i w from hi).exists.elim
      (fun _ hw => (Nat.not_succ_le_self _ hw).elim))
  succ_le_of_lt := by
    intro a b
    refine Germ.inductionOn₂ a b fun i j h => ?_
    exact ((index_lt_iff U i j).mp h).mono (fun _ => Nat.succ_le_of_lt)

instance indexNoMaxOrder : NoMaxOrder (Index U) where
  exists_gt a := Germ.inductionOn a fun i =>
    ⟨((fun w => (i w).succ) : Index U),
      (index_lt_iff U i _).mpr (.of_forall fun _ => Nat.lt_succ_self _)⟩

instance indexPredOrder : PredOrder (Index U) where
  pred := Germ.map Nat.pred
  pred_le a := Germ.inductionOn a fun i => .of_forall (fun _ => Nat.pred_le _)
  min_of_le_pred := by
    intro a
    refine Germ.inductionOn a fun i h => ?_
    have hz : ∀ᶠ w in U, i w = 0 := by
      filter_upwards [show ∀ᶠ w in U, i w ≤ (i w).pred from h] with w hw
      cases hi : i w with
      | zero => rfl
      | succ n =>
        simp only [hi, Nat.pred_succ] at hw
        exact (Nat.not_succ_le_self n hw).elim
    have he : (i : Index U) = ⊥ :=
      (show i =ᶠ[(U : Filter Ω)] (fun _ => 0) from hz).germ_eq
    rw [he]
    exact isMin_bot
  le_pred_of_lt := by
    intro a b
    refine Germ.inductionOn₂ a b fun i j h => ?_
    change ∀ᶠ w in U, i w ≤ (j w).pred
    filter_upwards [(index_lt_iff U i j).mp h] with w hw
    exact Order.le_pred_of_lt hw

@[simp] theorem index_succ_rep (i : Ω → ℕ) :
    Order.succ (i : Index U) = ((fun w => (i w).succ) : Index U) := rfl

@[simp] theorem index_pred_rep (i : Ω → ℕ) :
    Order.pred (i : Index U) = ((fun w => (i w).pred) : Index U) := rfl

instance indexStructure : OrderRelativization.orderLanguage.Structure (Index U) where
  funMap f := nomatch f
  RelMap | .parallel, a => a 0 < a 1

/-- The order on germs agrees with the strict-order ultraproduct structure. -/
def indexUltraproductIso : Index U ≃[OrderRelativization.orderLanguage]
    (U : Filter Ω).Product (fun _ => ℕ) where
  toEquiv := Quotient.congr (Equiv.refl _) (fun _ _ => Iff.rfl)
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    have h (i : Fin 2) : ∃ f : Ω → ℕ, (f : Index U) = a i :=
      Germ.inductionOn (a i) fun f => ⟨f, rfl⟩
    obtain ⟨i, hi⟩ := h 0
    obtain ⟨j, hj⟩ := h 1
    have ha : a = ![(i : Index U), (j : Index U)] := by
      funext k
      fin_cases k
      · exact hi.symm
      · exact hj.symm
    rw [ha]
    exact (index_lt_iff U i j).symm

theorem index_models_nat :
    Index U ⊨ OrderRelativization.orderLanguage.completeTheory ℕ := by
  apply ((indexUltraproductIso U).toElementaryEmbedding.theory_model_iff _).mpr
  constructor
  intro φ hφ
  exact (Language.Ultraproduct.sentence_realize (u := U) φ).mpr (.of_forall fun _ => hφ)

end
end YTheoryNIP.StepOne
