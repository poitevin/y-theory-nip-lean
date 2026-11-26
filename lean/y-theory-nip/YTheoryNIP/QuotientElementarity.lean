import YTheoryNIP.ClassicalTranslation
import Mathlib.ModelTheory.ElementaryMaps

/-! Elementary maps and sentences in the intrinsic quotient. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic
open scoped NNReal Classical FirstOrder

noncomputable section

universe u v

private abbrev G := CellGraph.language

private abbrev edgeContext (n : ℕ) : Context language n :=
  fun _ => (2 : ℚ≥0)

private def formulaVariables {n : ℕ} :
    Fin n ⊕ Fin 0 → BallTerm (edgeContext n) (2 : ℚ≥0) :=
  Sum.elim (fun i => .variable (.ofIndex i)) (fun i => i.elim0)

/-- A formula with its free variables in the second ball. -/
def translateFormula {n : ℕ} (φ : G.Formula (Fin n)) : BanachPredicate.{u} (edgeContext n) :=
  translate φ formulaVariables

theorem translateFormula_uniformlyDefinable {n : ℕ} (φ : G.Formula (Fin n)) :
    UniformlyDefinable.{u} (translateFormula φ) :=
  translate_uniformlyDefinable φ formulaVariables

theorem translateFormula_realize {n : ℕ} (φ : G.Formula (Fin n))
    (M : SecondBallModel.{u}) (v : Fin n → Edge M) :
    translateFormula φ M (fun i => (v i).val) = falseValue ↔
      φ.Realize (classOfEdge M ∘ v) := by
  have h := translate_agrees φ formulaVariables M (fun i => (v i).val) v
    (fun i => i.elim0) (by intro i; cases i with | inl _ => rfl | inr i => exact i.elim0)
  have hs : classOfEdge M ∘ (fun i : Fin 0 => i.elim0) =
      (default : Fin 0 → IntrinsicSignClass M) := Subsingleton.elim _ _
  change translate φ formulaVariables M (fun i => (v i).val) = falseValue ↔ _
  rw [h, hs]
  change bit (φ.Realize (classOfEdge M ∘ v)) = falseValue ↔ _
  by_cases hp : φ.Realize (classOfEdge M ∘ v)
  · simp [bit, hp]
  · have hne : trueValue ≠ falseValue := by
      intro h
      have h' := congrArg ((↑·) : TruthValue → ℝ) h
      norm_num at h'
    simp [bit, hp, hne]

private def sentencePredicate (φ : G.Sentence) : BanachPredicate.{u} (Context.empty language) :=
  translate φ (Sum.elim Empty.elim (fun i => i.elim0))

private theorem sentencePredicate_bit (φ : G.Sentence) (M : SecondBallModel.{u}) :
    sentencePredicate φ M (fun i => i.elim0) = bit (IntrinsicSignClass M ⊨ φ) := by
  have h := translate_agrees φ (Γ := Context.empty language)
    (Sum.elim Empty.elim (fun i => i.elim0)) M (fun i => i.elim0)
    (fun i => i.elim) (fun i => i.elim0)
    (by intro i; cases i with | inl i => exact i.elim | inr i => exact i.elim0)
  unfold sentencePredicate
  rw [h]
  congr 1
  have he : classOfEdge M ∘ (fun i : Empty => i.elim) =
      (default : Empty → IntrinsicSignClass M) := Subsingleton.elim _ _
  have hb : classOfEdge M ∘ (fun i : Fin 0 => i.elim0) =
      (default : Fin 0 → IntrinsicSignClass M) := Subsingleton.elim _ _
  rw [he, hb]
  rfl

private theorem sentencePredicate_isomorphism (φ : G.Sentence)
    {M : SecondBallModel.{u}} {N : SecondBallModel.{v}} (f : Isomorphism M.pre N.pre) :
    sentencePredicate φ M (fun i => i.elim0) = sentencePredicate φ N (fun i => i.elim0) :=
  (translate_isomorphism φ _ f _).trans
    (congrArg (sentencePredicate φ N) (Subsingleton.elim _ _))

/-- The quotient satisfies the same sentences across arbitrary carrier universes. -/
theorem intrinsicQuotient_sentence_iff (φ : G.Sentence) (M : SecondBallModel.{u})
    (N : SecondBallModel.{v}) : IntrinsicSignClass M ⊨ φ ↔ IntrinsicSignClass N ⊨ φ := by
  let M' : SecondBallModel.{max u v} := SecondBallModel.universeLift.{u, v} M
  let N' : SecondBallModel.{max u v} := SecondBallModel.universeLift.{v, u} N
  have hP : UniformlyDefinable.{max u v} (sentencePredicate.{max u v} φ) :=
    translate_uniformlyDefinable φ _
  have he := (sentencePredicate_isomorphism φ (SecondBallModel.liftIso.{u, v} M)).trans
    ((uniformlyDefinable_sentenceValue _ hP M' N').trans
      (sentencePredicate_isomorphism φ (SecondBallModel.liftIso.{v, u} N)).symm)
  rw [sentencePredicate_bit, sentencePredicate_bit] at he
  have hne : trueValue ≠ falseValue := by
    intro h
    have h' := congrArg ((↑·) : TruthValue → ℝ) h
    norm_num at h'
  by_cases hM : IntrinsicSignClass M ⊨ φ <;> by_cases hN : IntrinsicSignClass N ⊨ φ <;>
    simp_all [bit, Ne.symm hne]

private theorem mapEdge_neg {M : SecondBallModel.{u}} {N : SecondBallModel.{v}} (f : ElementaryEmbedding M.pre N.pre)
    (e : Edge M) : mapEdge f (negEdge M e) = negEdge N (mapEdge f e) := by
  apply Subtype.ext
  change f.toEmbedding.toFun (2 : ℚ≥0) (negPoint M.pre e.val) =
    negPoint N.pre (f.toEmbedding.toFun (2 : ℚ≥0) e.val)
  exact f.toEmbedding.map_function (ContinuousLogic.Examples.RationalBallFunction.neg
    (2 : ℚ≥0)) (fun _ => e.val)

/-- The induced map on sign classes of an elementary Banach-ball embedding. -/
def mapSignClass {M : SecondBallModel.{u}} {N : SecondBallModel.{v}} (f : ElementaryEmbedding M.pre N.pre) :
    IntrinsicSignClass M → IntrinsicSignClass N :=
  Quotient.map (mapEdge f) (by
    intro x y h
    change x = y ∨ x = negEdge M y at h
    change mapEdge f x = mapEdge f y ∨ mapEdge f x = negEdge N (mapEdge f y)
    rcases h with h | h
    · exact Or.inl (congrArg (mapEdge f) h)
    · exact Or.inr ((congrArg (mapEdge f) h).trans (mapEdge_neg f y)))

private theorem translateFormula_map {M : SecondBallModel.{u}} {N : SecondBallModel.{v}}
    (f : ElementaryEmbedding M.pre N.pre) {n : ℕ} (φ : G.Formula (Fin n))
    (a : M.pre.Assignment (edgeContext n)) :
    translateFormula φ M a = translateFormula φ N (f.toEmbedding.mapAssignment a) := by
  let M' : SecondBallModel.{max u v} := SecondBallModel.universeLift.{u, v} M
  let N' : SecondBallModel.{max u v} := SecondBallModel.universeLift.{v, u} N
  let eM : Isomorphism M.pre M'.pre := SecondBallModel.liftIso.{u, v} M
  let eN : Isomorphism N.pre N'.pre := SecondBallModel.liftIso.{v, u} N
  let g := (ElementaryEmbedding.ofIsomorphism eN).comp
    (f.comp (ElementaryEmbedding.ofIsomorphism eM.symm))
  have ha : g.toEmbedding.mapAssignment (eM.toEmbedding.mapAssignment a) =
      eN.toEmbedding.mapAssignment (f.toEmbedding.mapAssignment a) := by
    funext i
    change eN _ (f.toEmbedding _ ((eM.toEquiv _).symm ((eM.toEquiv _) (a i)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  calc
    _ = translateFormula φ M' (eM.toEmbedding.mapAssignment a) :=
      translate_isomorphism φ formulaVariables eM a
    _ = translateFormula φ N' (eN.toEmbedding.mapAssignment (f.toEmbedding.mapAssignment a)) := by
      rw [← ha]
      exact uniformlyDefinable_map _ (translateFormula_uniformlyDefinable φ) g _
    _ = _ := (translate_isomorphism φ formulaVariables eN _).symm

/-- Every elementary embedding of the Banach-ball models induces an elementary
embedding of their intrinsic classical quotients. -/
def quotientElementaryEmbedding {M : SecondBallModel.{u}} {N : SecondBallModel.{v}}
    (f : ElementaryEmbedding M.pre N.pre) :
    IntrinsicSignClass M ↪ₑ[G] IntrinsicSignClass N where
  toFun := mapSignClass f
  map_formula' := by
    intro n φ v
    have hex (i : Fin n) : ∃ e, classOfEdge M e = v i := by
      induction v i using Quotient.inductionOn with
      | _ e => exact ⟨e, rfl⟩
    choose e he using hex
    rw [← show classOfEdge M ∘ e = v from funext he]
    change φ.Realize (classOfEdge N ∘ (mapEdge f ∘ e)) ↔ _
    rw [← translateFormula_realize φ N (mapEdge f ∘ e), ← translateFormula_realize φ M e]
    have h := translateFormula_map f φ (fun i => (e i).val)
    change translateFormula φ M (fun i => (e i).val) =
      translateFormula φ N (fun i => (mapEdge f (e i)).val) at h
    rw [h]
    rfl

end
end YTheoryNIP.IntrinsicFormula
