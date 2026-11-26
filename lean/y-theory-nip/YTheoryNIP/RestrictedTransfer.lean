import YTheoryNIP.RestrictedQuantification
import YTheoryNIP.IntrinsicIncidence

/-! Transfer of binary identities on the intrinsic signed vectors. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic ContinuousLogic.Examples NormFormula.HalfGraph
open scoped NNReal

noncomputable section

universe u v

/-- The complete second-ball model on the concrete space. -/
def concreteModel : SecondBallModel.{0} :=
  SecondBallModel.ofBanach Y (Theory.models_completeTheory concreteY)

private abbrev oneContext : Context language 1 :=
  Context.cons (2 : ℚ≥0) (Context.empty language)

private def pairSubstitution :
    Term.Substitution (pairContext 2 2) (Context.cons (2 : ℚ≥0) oneContext)
  | _, .ofIndex i => Fin.cases (.variable (.ofIndex 0))
      (fun j => Fin.cases (.variable (.ofIndex 1)) (fun k => k.elim0) j) i

private theorem realize_pairSubstitution (φ : Formula language (pairContext 2 2))
    (M : SecondBallModel) (x y : Edge M) :
    (φ.substitute pairSubstitution).realize M.pre
      (secondCons M.pre x.val (secondCons M.pre y.val (fun i => i.elim0))) =
    φ.realize M.pre (Fin.cons x.val (fun _ => y.val)) := by
  rw [Formula.realize_substitute]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem pairFormula_map {M : SecondBallModel.{u}} {N : SecondBallModel.{v}}
    (f : ElementaryEmbedding M.pre N.pre) (φ : Formula language (pairContext 2 2))
    (x y : Edge M) :
    φ.realize M.pre (Fin.cons x.val (fun _ => y.val)) =
      φ.realize N.pre (Fin.cons (mapEdge f x).val (fun _ => (mapEdge f y).val)) := by
  rw [f.map_formula]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A binary identity valid on the two concrete edge arguments transfers to
the intrinsic edge arguments of every complete second-ball model. -/
theorem transfer_edge_pair (φ : Formula language (pairContext 2 2))
    (hφ : ∀ x y : Edge concreteModel,
      φ.realize concreteY (Fin.cons x.val (fun _ => y.val)) = trueValue)
    (M : SecondBallModel.{u}) (x y : Edge M) :
    φ.realize M.pre (Fin.cons x.val (fun _ => y.val)) = trueValue := by
  let f := φ.substitute pairSubstitution
  let P (N : SecondBallModel.{u}) (a : N.pre.Assignment (Context.empty language)) :=
    ⨆ y : Edge N, ⨆ x : Edge N,
      f.realize N.pre (secondCons N.pre x.val (secondCons N.pre y.val a))
  have hP : UniformlyDefinable P :=
    uniformlyDefinable_restrictedSup _
      (uniformlyDefinable_restrictedSup _ (uniformlyDefinable_formula f))
  let C : SecondBallModel.{u} := SecondBallModel.universeLift.{0, u} concreteModel
  let e : Isomorphism concreteModel.pre C.pre := SecondBallModel.liftIso.{0, u} concreteModel
  have hC (x y : Edge C) :
      φ.realize C.pre (Fin.cons x.val (fun _ => y.val)) = trueValue := by
    obtain ⟨a, rfl⟩ := mapEdge_surjective e x
    obtain ⟨b, rfl⟩ := mapEdge_surjective e y
    rw [← pairFormula_map (ElementaryEmbedding.ofIsomorphism e)]
    exact hφ a b
  have h₀ : P C (fun i => i.elim0) = trueValue := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro y
    apply iSup_le
    intro x
    change (φ.substitute pairSubstitution).realize C.pre
      (secondCons C.pre x.val (secondCons C.pre y.val (fun i => i.elim0))) ≤ trueValue
    rw [realize_pairSubstitution]
    exact (hC x y).le
  have hM := (uniformlyDefinable_sentenceValue P hP M C).trans h₀
  have hle : f.realize M.pre (secondCons M.pre x.val (secondCons M.pre y.val
      (fun i => i.elim0))) ≤ P M (fun i => i.elim0) := by
    apply (le_iSup (fun x : Edge M => f.realize M.pre (secondCons M.pre x.val
      (secondCons M.pre y.val (fun i => i.elim0)))) x).trans
    exact le_iSup (fun y : Edge M => ⨆ x : Edge M, f.realize M.pre
      (secondCons M.pre x.val (secondCons M.pre y.val (fun i => i.elim0)))) y
  change (φ.substitute pairSubstitution).realize M.pre _ ≤ _ at hle
  rw [realize_pairSubstitution, hM] at hle
  exact le_antisymm hle bot_le

private def discreteTest (φ : Formula language (pairContext 2 2)) :
    Formula language (pairContext 2 2) :=
  composeClamped (fun (v : Fin 1 → TruthValue) => (v 0 : ℝ) * (1 - (v 0 : ℝ)))
    (by fun_prop) (fun _ => φ)

private theorem eval_discreteTest (φ : Formula language (pairContext 2 2))
    (M : SecondBallModel) (a : M.pre.Assignment (pairContext 2 2)) :
    (discreteTest φ).realize M.pre a = trueValue ↔
      (φ.realize M.pre a : ℝ) = 0 ∨ (φ.realize M.pre a : ℝ) = 1 := by
  rw [discreteTest, eval_composeClamped, encode_eq_trueValue_iff]
  let r : TruthValue := φ.realize M.pre a
  have h := mul_nonneg r.property.1 (sub_nonneg.mpr r.property.2)
  constructor
  · intro h'
    rcases mul_eq_zero.mp (le_antisymm h' h) with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr (sub_eq_zero.mp h₂).symm
  · rintro (h' | h') <;> simp [h']

private theorem concrete_signed (x : Edge concreteModel) :
    ∃ s : SignedQuotient.SignedVector, s.val = (x.val : RationalNormBall Y 2).val :=
  (edgeValue_Y_zero_iff x.val).mp x.property

theorem deltaFormula_discrete_on_edges (M : SecondBallModel.{u}) (x y : Edge M) :
    (deltaFormula.realize M.pre (Fin.cons x.val (fun _ => y.val)) : ℝ) = 0 ∨
    (deltaFormula.realize M.pre (Fin.cons x.val (fun _ => y.val)) : ℝ) = 1 := by
  apply (eval_discreteTest deltaFormula M _).mp
  refine transfer_edge_pair (discreteTest deltaFormula) ?_ M x y
  intro a b
  apply (eval_discreteTest deltaFormula concreteModel _).mpr
  obtain ⟨s, hs⟩ := concrete_signed a
  obtain ⟨t, ht⟩ := concrete_signed b
  have ha : (a.val : RationalNormBall Y 2) = ⟨s.val, by
    exact_mod_cast SignedQuotient.norm_signedVector_le_two s⟩ := Subtype.ext hs.symm
  have hb : (b.val : RationalNormBall Y 2) = ⟨t.val, by
    exact_mod_cast SignedQuotient.norm_signedVector_le_two t⟩ := Subtype.ext ht.symm
  let v : ℝ := (deltaFormula.realize concreteY
    (Fin.cons (a.val : RationalNormBall Y 2) (fun _ => b.val)) : ℝ)
  change v = 0 ∨ v = 1
  have hv : v = SignedQuotient.delta (Quotient.mk SignedQuotient.signSetoid s)
      (Quotient.mk SignedQuotient.signSetoid t) := by
    dsimp only [v]
    rw [ha, hb]
    exact eval_deltaFormula_Y s t
  rw [hv, SignedQuotient.delta_eq_discrete]
  split_ifs <;> simp

theorem muFormula_discrete_on_edges (M : SecondBallModel.{u}) (x y : Edge M) :
    (muFormula.realize M.pre (Fin.cons x.val (fun _ => y.val)) : ℝ) = 0 ∨
    (muFormula.realize M.pre (Fin.cons x.val (fun _ => y.val)) : ℝ) = 1 := by
  apply (eval_discreteTest muFormula M _).mp
  refine transfer_edge_pair (discreteTest muFormula) ?_ M x y
  intro a b
  apply (eval_discreteTest muFormula concreteModel _).mpr
  obtain ⟨s, hs⟩ := concrete_signed a
  obtain ⟨t, ht⟩ := concrete_signed b
  have ha : (a.val : RationalNormBall Y 2) = ⟨s.val, by
    exact_mod_cast SignedQuotient.norm_signedVector_le_two s⟩ := Subtype.ext hs.symm
  have hb : (b.val : RationalNormBall Y 2) = ⟨t.val, by
    exact_mod_cast SignedQuotient.norm_signedVector_le_two t⟩ := Subtype.ext ht.symm
  let v : ℝ := (muFormula.realize concreteY
    (Fin.cons (a.val : RationalNormBall Y 2) (fun _ => b.val)) : ℝ)
  change v = 0 ∨ v = 1
  have hv : v = SignedQuotient.mu (Quotient.mk SignedQuotient.signSetoid s)
      (Quotient.mk SignedQuotient.signSetoid t) := by
    dsimp only [v]
    rw [ha, hb]
    exact eval_muFormula_Y s t
  rw [hv]
  obtain ⟨p, hp⟩ := SignedQuotient.classOf_bijective.surjective
    (Quotient.mk SignedQuotient.signSetoid s)
  obtain ⟨q, hq⟩ := SignedQuotient.classOf_bijective.surjective
    (Quotient.mk SignedQuotient.signSetoid t)
  rw [← hp, ← hq, SignedQuotient.mu_classOf]
  split_ifs <;> simp

end
end YTheoryNIP.IntrinsicFormula
