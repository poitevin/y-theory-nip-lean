import YTheoryNIP.QuotientElementarity
import YTheoryNIP.OrderRelativization
import YTheoryNIP.ConcreteOrder

/-! The interpreted order and its theory in the complete Banach-ball models. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open OrderRelativization
open scoped NNReal FirstOrder

noncomputable section

universe u v

private abbrev G := CellGraph.language

def signedEquiv : Edge concreteModel ≃ SignedQuotient.SignedVector where
  toFun x := ⟨(x.val : RationalNormBall Y 2).val, by
    obtain ⟨y, hy⟩ := (edgeValue_Y_zero_iff x.val).mp x.property
    rw [← hy]
    exact y.property⟩
  invFun y := ⟨⟨y.val, by exact_mod_cast SignedQuotient.norm_signedVector_le_two y⟩,
    (edgeValue_Y_zero_iff _).mpr ⟨y, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem signedEquiv_sign (x y : Edge concreteModel) :
    (intrinsicSignSetoid concreteModel).r x y ↔
      SignedQuotient.signSetoid.r (signedEquiv x) (signedEquiv y) := by
  change (x = y ∨ x = negEdge concreteModel y) ↔
    ((x.val : RationalNormBall Y 2).val = (y.val : RationalNormBall Y 2).val ∨
      (x.val : RationalNormBall Y 2).val = -(y.val : RationalNormBall Y 2).val)
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg (fun e : Edge concreteModel => (e.val : RationalNormBall Y 2).val) h)
    · exact Or.inr (congrArg (fun e : Edge concreteModel => (e.val : RationalNormBall Y 2).val) h)
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (Subtype.ext h))
    · exact Or.inr (Subtype.ext (Subtype.ext h))

/-- The intrinsic construction at the concrete Banach model agrees with the
previously verified concrete signed-vector quotient. -/
def concreteQuotientIso : IntrinsicSignClass concreteModel ≃[G] SignedQuotient.SignClass where
  toEquiv := Quotient.congr signedEquiv signedEquiv_sign
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    obtain ⟨x, hx⟩ : ∃ x, classOfEdge concreteModel x = a 0 :=
      Quotient.inductionOn (a 0) (fun x => ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ : ∃ y, classOfEdge concreteModel y = a 1 :=
      Quotient.inductionOn (a 1) (fun y => ⟨y, rfl⟩)
    change SignedQuotient.mu ((Quotient.congr signedEquiv signedEquiv_sign) (a 0))
        ((Quotient.congr signedEquiv signedEquiv_sign) (a 1)) = 1 ↔
      (intrinsicMu concreteModel (a 0) (a 1) : ℝ) = 1
    rw [← hx, ← hy]
    change SignedQuotient.mu (Quotient.mk SignedQuotient.signSetoid (signedEquiv x))
        (Quotient.mk SignedQuotient.signSetoid (signedEquiv y)) = 1 ↔
      (muFormula.realize concreteY (Fin.cons x.val (fun _ => y.val)) : ℝ) = 1
    have h := eval_muFormula_Y (signedEquiv x) (signedEquiv y)
    exact iff_of_eq (congrArg (fun t : ℝ => t = 1) h.symm)

abbrev InterpretedOrder (M : SecondBallModel.{u}) := Row (IntrinsicSignClass M)

private def concreteRowIso : InterpretedOrder concreteModel ≃[orderLanguage]
    Row SignedQuotient.SignClass where
  toEquiv := concreteQuotientIso.toEquiv.subtypeEquiv (fun x =>
    (concreteQuotientIso.toElementaryEmbedding.map_formula CellGraph.thetaFirstRow ![x]).symm)
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    exact concreteQuotientIso.toElementaryEmbedding.map_formula CellGraph.thetaEarlier
      ![(a 0).val, (a 1).val]

private def natRowIso : ℕ ≃[orderLanguage] Row SignedQuotient.SignClass where
  toEquiv := ConcreteOrder.orderIso.toEquiv
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    exact ConcreteOrder.orderIso.map_rel_iff'

/-- In the concrete model the interpreted strict order is isomorphic to the naturals. -/
def concreteOrderIso : ℕ ≃[orderLanguage] InterpretedOrder concreteModel :=
  concreteRowIso.symm.comp natRowIso

/-- The interpretation has the complete theory of the natural-number strict
order in each Banach model. -/
theorem interpretedOrder_sentence_iff (M : SecondBallModel.{u}) (φ : orderLanguage.Sentence) :
    InterpretedOrder M ⊨ φ ↔ ℕ ⊨ φ := by
  calc
    InterpretedOrder M ⊨ φ ↔ IntrinsicSignClass M ⊨ relativize φ :=
      (relativize_sentence_realize φ).symm
    _ ↔ IntrinsicSignClass concreteModel ⊨ relativize φ :=
      intrinsicQuotient_sentence_iff (relativize φ) M concreteModel
    _ ↔ InterpretedOrder concreteModel ⊨ φ := relativize_sentence_realize φ
    _ ↔ ℕ ⊨ φ := (concreteOrderIso.toElementaryEmbedding.map_sentence φ).symm

theorem interpretedOrder_models (M : SecondBallModel.{u}) :
    InterpretedOrder M ⊨ orderLanguage.completeTheory ℕ :=
  ⟨fun φ hφ => (interpretedOrder_sentence_iff M φ).mpr hφ⟩

/-- The induced elementary map of the parameter-free interpreted orders. -/
def orderElementaryEmbedding {M : SecondBallModel.{u}} {N : SecondBallModel.{v}}
    (f : ElementaryEmbedding M.pre N.pre) :
    InterpretedOrder M ↪ₑ[orderLanguage] InterpretedOrder N :=
  mapRow (quotientElementaryEmbedding f)

end
end YTheoryNIP.IntrinsicFormula
