import YTheoryNIP.AuxiliaryBanachTerms
import YTheoryNIP.AuxiliaryBallStructure
import ContinuousLogic.Syntax.FiniteQuantification

/-! Approximate formula translation on standard Hilbert-and-index carriers. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples
open scoped NNReal

noncomputable section

universe u

structure StandardPresentation where
  I : Type u
  H : Type u
  [indexNonempty : Nonempty I]
  [indexLT : LT I]
  [hilbertGroup : NormedAddCommGroup H]
  [hilbertInner : InnerProductSpace ℝ H]
  axes : Axes I H

attribute [instance] StandardPresentation.indexNonempty StandardPresentation.indexLT
  StandardPresentation.hilbertGroup StandardPresentation.hilbertInner

private theorem hContext_cons {n : ℕ} (R : ℚ≥0) (Γ : Context banachLanguage n) :
    HContext (Context.cons R Γ) = Context.cons (some R) (HContext Γ) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem assignment_cast_heq {n : ℕ} {Γ Δ : Context language n}
    (M : Prestructure language) (h : Γ = Δ) (a : M.Assignment Δ) (i : Fin n) :
    HEq ((h ▸ a : M.Assignment Γ) i) (a i) := by
  subst h
  rfl

private abbrev bcons {n : ℕ} {Γ : Context banachLanguage n} (P : StandardPresentation.{u})
    (R : ℚ≥0) (x : RationalNormBall (Interpreted P.axes) R)
    (a : (banachStructure P.axes).Assignment Γ) :
    (banachStructure P.axes).Assignment (Context.cons R Γ) := Fin.cons x a

private theorem realize_cast_context_cons {n : ℕ} {Γ : Context banachLanguage n}
    (R : ℚ≥0) (φ : Formula language (HContext (Context.cons R Γ)))
    (P : StandardPresentation.{u}) (x : RationalNormBall (Interpreted P.axes) R)
    (a : (banachStructure P.axes).Assignment Γ) :
    (φ.castContext (hContext_cons R Γ)).realize (standard P.axes).toPrestructure
      (hcons R (standard P.axes).toPrestructure (ballEquiv P.axes R x).val
        (banachAssignment P.axes a)) =
    φ.realize (standard P.axes).toPrestructure (banachAssignment P.axes (bcons P R x a)) := by
  rw [Formula.realize_castContext]
  congr 1
  funext i
  have h := assignment_cast_heq (standard P.axes).toPrestructure (hContext_cons R Γ)
    (hcons R (standard P.axes).toPrestructure (ballEquiv P.axes R x).val
      (banachAssignment P.axes a)) i
  cases i using Fin.cases
  · exact eq_of_heq h
  · exact eq_of_heq h

private def complementGate : Connective 1 :=
  Connective.ofContinuous (fun v => IntrinsicFormula.flip (v 0)) (by
    apply Continuous.subtype_mk
    fun_prop)

private def complement {n : ℕ} {Γ : Context language n} (φ : Formula language Γ) :
    Formula language Γ := .connective complementGate (fun _ => φ)

private theorem flip_iInf_flip {J : Type*} (g : J → TruthValue) :
    IntrinsicFormula.flip (⨅ j, IntrinsicFormula.flip (g j)) = ⨆ j, g j := by
  let e : TruthValue ≃o TruthValueᵒᵈ := {
    toFun := IntrinsicFormula.flip
    invFun := IntrinsicFormula.flip
    left_inv x := by apply Subtype.ext; change 1 - (1 - (x : ℝ)) = _; ring
    right_inv x := by
      change IntrinsicFormula.flip (IntrinsicFormula.flip (OrderDual.ofDual x)) = _
      apply Subtype.ext
      change 1 - (1 - ((OrderDual.ofDual x : TruthValue) : ℝ)) = _
      ring_nf
      rfl
    map_rel_iff' := by
      intro a b
      change 1 - (b : ℝ) ≤ 1 - (a : ℝ) ↔ (a : ℝ) ≤ (b : ℝ)
      constructor <;> intro h <;> linarith }
  exact e.injective (by
    rw [show e (⨆ j, g j) = (⨅ j, IntrinsicFormula.flip (g j) : TruthValue) from e.map_iSup g]
    exact e.right_inv _)

private theorem abs_iInf_eq_sup_complement {J : Type*} (g : J → TruthValue) (z : TruthValue) :
    |((⨆ j, g j : TruthValue) : ℝ) - (IntrinsicFormula.flip z : ℝ)| =
      |((⨅ j, IntrinsicFormula.flip (g j) : TruthValue) : ℝ) - (z : ℝ)| := by
  rw [← flip_iInf_flip g]
  change |(1 - ((⨅ j, IntrinsicFormula.flip (g j) : TruthValue) : ℝ)) -
    (1 - (z : ℝ))| = _
  rw [show (1 - ((⨅ j, IntrinsicFormula.flip (g j) : TruthValue) : ℝ)) -
    (1 - (z : ℝ)) = -(((⨅ j, IntrinsicFormula.flip (g j) : TruthValue) : ℝ) -
      (z : ℝ)) by ring,abs_neg]

private theorem approximate_restricted {n : ℕ} {Γ : Context banachLanguage n}
    (R : ℚ≥0) (ψ : Formula language (Context.cons (some R) (HContext Γ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Formula language (HContext Γ), ∀ (P : StandardPresentation.{u})
      (a : (banachStructure P.axes).Assignment Γ),
      |((⨅ x : RationalNormBall (Interpreted P.axes) R,
          ψ.realize (standard P.axes).toPrestructure
            (hcons R (standard P.axes).toPrestructure (ballEquiv P.axes R x).val
              (banachAssignment P.axes a)) : TruthValue) : ℝ) -
        (φ.realize (standard P.axes).toPrestructure (banachAssignment P.axes a) : ℝ)| < ε := by
  obtain ⟨k,hk,he⟩ := exists_uniform_penalty ψ hε
  refine ⟨penaltyFormula ψ k,fun P a => ?_⟩
  let g (x : ZeroBall P.axes R) :=
    ψ.realize (standard P.axes).toPrestructure
      (hcons R (standard P.axes).toPrestructure x.val (banachAssignment P.axes a))
  change |((⨅ x, g (ballEquiv P.axes R x) : TruthValue) : ℝ) -
    ((penaltyFormula ψ k).realize (standard P.axes).toPrestructure
      (banachAssignment P.axes a) : ℝ)| < ε
  rw [Equiv.iInf_comp (g := g) (ballEquiv P.axes R),Set.Icc.coe_iInf zero_le_one]
  have h := restrictedInf_error P.axes ψ k hk (banachAssignment P.axes a)
  rw [abs_of_nonneg h.1]
  exact h.2.trans_lt he

/-- Every Banach formula has auxiliary approximants on tuples in the
interpreted ball sorts. The same formula works for all standard
presentations, with free variables in Hilbert balls of the same radii. -/
theorem formula_approximation {n : ℕ} {Γ : Context banachLanguage n}
    (φ : Formula banachLanguage Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Formula language (HContext Γ), ∀ (P : StandardPresentation.{u})
      (a : (banachStructure P.axes).Assignment Γ),
      |(φ.realize (banachStructure P.axes).toPrestructure a : ℝ) -
        (ψ.realize (standard P.axes).toPrestructure (banachAssignment P.axes a) : ℝ)| < ε := by
  induction φ generalizing ε with
  | distance t w =>
    exact ⟨distanceFormula t w,fun P a => by rw [distanceFormula_eval,sub_self,abs_zero]; exact hε⟩
  | predicate symbol _ => nomatch symbol
  | constant v =>
    exact ⟨.constant v,fun _ _ => by simpa only [Formula.realize,sub_self,abs_zero] using hε⟩
  | connective g fs ih =>
    obtain ⟨δ,hδ,hg⟩ := g.exists_coordinatewise_tolerance hε
    choose ψ hψ using fun i => ih i hδ
    exact ⟨.connective g ψ,fun P a => hg _ _ (fun i => hψ i P a)⟩
  | iInf R b ih =>
    obtain ⟨θ,hθ⟩ := ih (show 0 < ε/2 by positivity)
    let t := θ.castContext (hContext_cons R _)
    obtain ⟨ψ,hψ⟩ := approximate_restricted R t (show 0 < ε/2 by positivity)
    refine ⟨ψ,fun P a => ?_⟩
    letI : Nonempty (RationalNormBall (Interpreted P.axes) R) := ⟨rationalBallZero R⟩
    let f (x : RationalNormBall (Interpreted P.axes) R) :=
      b.realize (banachStructure P.axes).toPrestructure (bcons P R x a)
    let g (x : RationalNormBall (Interpreted P.axes) R) :=
      t.realize (standard P.axes).toPrestructure
        (hcons R (standard P.axes).toPrestructure (ballEquiv P.axes R x).val
          (banachAssignment P.axes a))
    have hfg : |((⨅ x, f x : TruthValue) : ℝ) - ((⨅ x, g x : TruthValue) : ℝ)| ≤ ε/2 := by
      apply abs_coe_iInf_sub_coe_iInf_le
      intro x
      have h := (hθ P (bcons P R x a)).le
      dsimp [f,g,t]
      rw [realize_cast_context_cons]
      exact h
    change |((⨅ x, f x : TruthValue) : ℝ) -
      (ψ.realize (standard P.axes).toPrestructure (banachAssignment P.axes a) : ℝ)| < ε
    exact (abs_sub_le _ ((⨅ x, g x : TruthValue) : ℝ) _).trans_lt (by linarith [hψ P a])
  | iSup R b ih =>
    obtain ⟨θ,hθ⟩ := ih (show 0 < ε/2 by positivity)
    let t := θ.castContext (hContext_cons R _)
    obtain ⟨ψ,hψ⟩ := approximate_restricted R (complement t) (show 0 < ε/2 by positivity)
    refine ⟨complement ψ,fun P a => ?_⟩
    letI : Nonempty (RationalNormBall (Interpreted P.axes) R) := ⟨rationalBallZero R⟩
    let f (x : RationalNormBall (Interpreted P.axes) R) :=
      b.realize (banachStructure P.axes).toPrestructure (bcons P R x a)
    let g (x : RationalNormBall (Interpreted P.axes) R) :=
      t.realize (standard P.axes).toPrestructure
        (hcons R (standard P.axes).toPrestructure (ballEquiv P.axes R x).val
          (banachAssignment P.axes a))
    have hfg : |((⨆ x, f x : TruthValue) : ℝ) - ((⨆ x, g x : TruthValue) : ℝ)| ≤ ε/2 := by
      apply abs_coe_iSup_sub_coe_iSup_le
      intro x
      dsimp [f,g,t]
      rw [realize_cast_context_cons]
      exact (hθ P (bcons P R x a)).le
    let z := ψ.realize (standard P.axes).toPrestructure (banachAssignment P.axes a)
    have hg : |((⨆ x, g x : TruthValue) : ℝ) - (IntrinsicFormula.flip z : ℝ)| < ε/2 := by
      rw [abs_iInf_eq_sup_complement]
      exact hψ P a
    change |((⨆ x, f x : TruthValue) : ℝ) - (IntrinsicFormula.flip z : ℝ)| < ε
    exact (abs_sub_le _ ((⨆ x, g x : TruthValue) : ℝ) _).trans_lt (by linarith)

/-- A model of the auxiliary theory with complete Hilbert sorts. -/
structure CompletePresentation where
  aux : Prestructure.{0,0,0,u} language
  modelsY : Theory.Models theory aux
  complete (R : ℚ≥0) : CompleteSpace (aux.Carrier (some R))

instance (P : CompletePresentation.{u}) (R : ℚ≥0) : CompleteSpace (P.aux.Carrier (some R)) :=
  P.complete R

abbrev CompletePresentation.Banach (P : CompletePresentation.{u}) :=
  modelBanachPrestructure P.aux P.modelsY P.complete

def modelAssignment {n : ℕ} {Γ : Context banachLanguage n} (P : CompletePresentation.{u})
    (a : P.Banach.Assignment Γ) : P.aux.Assignment (HContext Γ) :=
  fun i => (a i).val

theorem modelTerm_eval {n : ℕ} {Γ : Context banachLanguage n} (P : CompletePresentation.{u})
    (a : P.Banach.Assignment Γ) :
    ∀ {r : ℚ≥0} (t : Term banachLanguage Γ r),
      (liftTerm t).realize P.aux (modelAssignment P a) = (t.realize P.Banach a).val
  | _, .variable (.ofIndex _) => rfl
  | _, .func (symbolArity := k) f args => by
    have ih (i : Fin k) := modelTerm_eval P a (args i)
    apply congrArg (P.aux.functionInterpretation (.hilbert f))
    funext i
    exact ih i
termination_by structural _ t => t

theorem modelDistanceFormula_eval {n : ℕ} {Γ : Context banachLanguage n} {R : ℚ≥0}
    (P : CompletePresentation.{u}) (x y : Term banachLanguage Γ R) (a : P.Banach.Assignment Γ) :
    (distanceFormula x y).realize P.aux (modelAssignment P a) =
      (Formula.distance x y).realize P.Banach a := by
  apply Subtype.ext
  rw [distanceFormula,Formula.realize.eq_def]
  change (IntrinsicFormula.encode (normScale (R+R) *
    ((differenceFormula (liftTerm x) (liftTerm y)).realize P.aux
      (modelAssignment P a) : ℝ) / IntrinsicFormula.boundary R) : ℝ) = _
  rw [eval_differenceFormula,modelTerm_eval,modelTerm_eval]
  let p := x.realize P.Banach a
  let q := y.realize P.Banach a
  have h : (normalizedDistance P.Banach R p q : ℝ) =
      augmentedDist P.aux R p.val q.val / IntrinsicFormula.boundary R := by
    rw [normalizedDistance_coe,NNReal.coe_div]
    rfl
  change (IntrinsicFormula.encode
    (augmentedDist P.aux R p.val q.val / IntrinsicFormula.boundary R) : ℝ) =
      (normalizedDistance P.Banach R p q : ℝ)
  rw [← h]
  change min 1 (max 0 (normalizedDistance P.Banach R p q : ℝ)) = _
  rw [max_eq_right (normalizedDistance P.Banach R p q).property.1,
    min_eq_right (normalizedDistance P.Banach R p q).property.2]

private abbrev mcons {n : ℕ} {Γ : Context banachLanguage n} (P : CompletePresentation.{u})
    (R : ℚ≥0) (x : ModelBall P.aux R) (a : P.Banach.Assignment Γ) :
    P.Banach.Assignment (Context.cons R Γ) := Fin.cons x a

private theorem realize_model_cast_context_cons {n : ℕ} {Γ : Context banachLanguage n}
    (R : ℚ≥0) (φ : Formula language (HContext (Context.cons R Γ)))
    (P : CompletePresentation.{u}) (x : ModelBall P.aux R) (a : P.Banach.Assignment Γ) :
    (φ.castContext (hContext_cons R Γ)).realize P.aux
      (hcons R P.aux x.val (modelAssignment P a)) =
    φ.realize P.aux (modelAssignment P (mcons P R x a)) := by
  rw [Formula.realize_castContext]
  congr 1
  funext i
  have h := assignment_cast_heq P.aux (hContext_cons R Γ)
    (hcons R P.aux x.val (modelAssignment P a)) i
  cases i using Fin.cases <;> exact eq_of_heq h

private theorem approximate_model_restricted {n : ℕ} {Γ : Context banachLanguage n}
    (R : ℚ≥0) (ψ : Formula language (Context.cons (some R) (HContext Γ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Formula language (HContext Γ), ∀ (P : CompletePresentation.{u})
      (a : P.Banach.Assignment Γ),
      |((⨅ x : ModelBall P.aux R, ψ.realize P.aux
          (hcons R P.aux x.val (modelAssignment P a)) : TruthValue) : ℝ) -
        (φ.realize P.aux (modelAssignment P a) : ℝ)| < ε := by
  obtain ⟨φ,hφ⟩ := restrictedInf_uniform_model ψ hε
  refine ⟨φ,fun P a => ?_⟩
  letI := modelBall_nonempty P.aux P.modelsY R
  rw [Set.Icc.coe_iInf zero_le_one]
  exact hφ P.aux P.modelsY (modelAssignment P a)

/-- Uniform translation of every Banach formula in arbitrary complete
models of the auxiliary theory. -/
theorem modelFormula_approximation {n : ℕ} {Γ : Context banachLanguage n}
    (φ : Formula banachLanguage Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Formula language (HContext Γ), ∀ (P : CompletePresentation.{u})
      (a : P.Banach.Assignment Γ),
      |(φ.realize P.Banach a : ℝ) -
        (ψ.realize P.aux (modelAssignment P a) : ℝ)| < ε := by
  induction φ generalizing ε with
  | distance t w =>
    exact ⟨distanceFormula t w,fun P a => by rw [modelDistanceFormula_eval P,sub_self,abs_zero]; exact hε⟩
  | predicate symbol _ => nomatch symbol
  | constant v =>
    exact ⟨.constant v,fun _ _ => by simpa only [Formula.realize,sub_self,abs_zero] using hε⟩
  | connective g fs ih =>
    obtain ⟨δ,hδ,hg⟩ := g.exists_coordinatewise_tolerance hε
    choose ψ hψ using fun i => ih i hδ
    exact ⟨.connective g ψ,fun P a => hg _ _ (fun i => hψ i P a)⟩
  | iInf R b ih =>
    obtain ⟨θ,hθ⟩ := ih (show 0 < ε/2 by positivity)
    let t := θ.castContext (hContext_cons R _)
    obtain ⟨ψ,hψ⟩ := approximate_model_restricted R t (show 0 < ε/2 by positivity)
    refine ⟨ψ,fun P a => ?_⟩
    letI : Nonempty (ModelBall P.aux R) := modelBall_nonempty P.aux P.modelsY R
    let f (x : ModelBall P.aux R) :=
      b.realize P.Banach (mcons P R x a)
    let g (x : ModelBall P.aux R) :=
      t.realize P.aux
        (hcons R P.aux x.val
          (modelAssignment P a))
    have hfg : |((⨅ x, f x : TruthValue) : ℝ) - ((⨅ x, g x : TruthValue) : ℝ)| ≤ ε/2 := by
      apply abs_coe_iInf_sub_coe_iInf_le
      intro x
      have h := (hθ P (mcons P R x a)).le
      dsimp [f,g,t]
      rw [realize_model_cast_context_cons]
      exact h
    change |((⨅ x, f x : TruthValue) : ℝ) -
      (ψ.realize P.aux (modelAssignment P a) : ℝ)| < ε
    exact (abs_sub_le _ ((⨅ x, g x : TruthValue) : ℝ) _).trans_lt (by linarith [hψ P a])
  | iSup R b ih =>
    obtain ⟨θ,hθ⟩ := ih (show 0 < ε/2 by positivity)
    let t := θ.castContext (hContext_cons R _)
    obtain ⟨ψ,hψ⟩ := approximate_model_restricted R (complement t) (show 0 < ε/2 by positivity)
    refine ⟨complement ψ,fun P a => ?_⟩
    letI : Nonempty (ModelBall P.aux R) := modelBall_nonempty P.aux P.modelsY R
    let f (x : ModelBall P.aux R) :=
      b.realize P.Banach (mcons P R x a)
    let g (x : ModelBall P.aux R) :=
      t.realize P.aux
        (hcons R P.aux x.val
          (modelAssignment P a))
    have hfg : |((⨆ x, f x : TruthValue) : ℝ) - ((⨆ x, g x : TruthValue) : ℝ)| ≤ ε/2 := by
      apply abs_coe_iSup_sub_coe_iSup_le
      intro x
      dsimp [f,g,t]
      rw [realize_model_cast_context_cons]
      exact (hθ P (mcons P R x a)).le
    let z := ψ.realize P.aux (modelAssignment P a)
    have hg : |((⨆ x, g x : TruthValue) : ℝ) - (IntrinsicFormula.flip z : ℝ)| < ε/2 := by
      rw [abs_iInf_eq_sup_complement]
      exact hψ P a
    change |((⨆ x, f x : TruthValue) : ℝ) - (IntrinsicFormula.flip z : ℝ)| < ε
    exact (abs_sub_le _ ((⨆ x, g x : TruthValue) : ℝ) _).trans_lt (by linarith)

end
end YTheoryNIP.AuxiliaryLanguage
