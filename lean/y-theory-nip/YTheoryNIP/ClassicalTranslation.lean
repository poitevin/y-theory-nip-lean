import YTheoryNIP.QuotientPredicates

/-! The classical quotient formulas as uniform limits of pure Banach formulas. -/

namespace YTheoryNIP.IntrinsicFormula

open ContinuousLogic
open scoped NNReal Classical

noncomputable section

universe u v

abbrev BanachPredicate {k : ℕ} (Γ : Context language k) :=
  (M : SecondBallModel.{u}) → M.pre.Assignment Γ → TruthValue

private def implicationGate : Connective 2 :=
  Connective.ofContinuous (fun v => max (flip (v 0)) (v 1)) (by
    have h : Continuous flip := by
      apply Continuous.subtype_mk
      fun_prop
    exact (h.comp (continuous_apply 0)).max (continuous_apply 1))

private theorem implicationGate_eval (a b : TruthValue) :
    implicationGate ![a, b] = max (flip a) b := rfl

theorem uniformlyDefinable_connective {k n : ℕ} {Γ : Context language k}
    (g : Connective n) (P : Fin n → BanachPredicate.{u} Γ) (hP : ∀ i, UniformlyDefinable.{u} (P i)) :
    UniformlyDefinable.{u} (fun M a => g (fun i => P i M a)) := by
  intro ε hε
  obtain ⟨δ, hδ, hg⟩ := g.exists_coordinatewise_tolerance hε
  choose φ hφ using fun i => hP i δ hδ
  exact ⟨.connective g φ, fun M a => hg _ _ (fun i => hφ i M a)⟩

private abbrev G := CellGraph.language

private def interpretTerm {α : Type*} {k : ℕ} {Γ : Context language k}
    (ρ : α → BallTerm Γ (2 : ℚ≥0)) : G.Term α → BallTerm Γ (2 : ℚ≥0)
  | .var i => ρ i
  | .func f _ => nomatch f

private def underAll {α : Type*} {n k : ℕ} {Γ : Context language k}
    (ρ : α ⊕ Fin n → BallTerm Γ (2 : ℚ≥0)) :
    α ⊕ Fin (n + 1) → BallTerm (Context.cons (2 : ℚ≥0) Γ) (2 : ℚ≥0) :=
  Sum.elim (fun a => (ρ (.inl a)).rename (fun {_} var => var.weaken (2 : ℚ≥0)))
    (Fin.snoc (fun i => (ρ (.inr i)).rename (fun {_} var => var.weaken (2 : ℚ≥0)))
      (.variable (.ofIndex 0)))

/-- Uniformly definable translation with value one for truth. Free and
in-scope bound variables are assigned pure-language terms of sort `B₂`. -/
def translate {α : Type*} {n : ℕ} (φ : G.BoundedFormula α n) :
    {k : ℕ} → {Γ : Context language k} →
    (α ⊕ Fin n → BallTerm Γ (2 : ℚ≥0)) → BanachPredicate.{u} Γ :=
  match φ with
  | .falsum => fun _ _ _ => trueValue
  | .equal t u => fun ρ M a =>
    flip ((applyPair deltaFormula (interpretTerm ρ t) (interpretTerm ρ u)).realize M.pre a)
  | .rel .parallel t => fun ρ M a =>
    (applyPair muFormula (interpretTerm ρ (t 0)) (interpretTerm ρ (t 1))).realize M.pre a
  | .imp p q => fun ρ M a => max (flip (translate p ρ M a)) (translate q ρ M a)
  | .all p => fun ρ M a => ⨅ e : Edge M, translate p (underAll ρ) M (secondCons M.pre e.val a)

/-- The translation has uniform approximations by formulas in the pure
rational Banach-ball language. -/
theorem translate_uniformlyDefinable {α : Type*} {n : ℕ} (φ : G.BoundedFormula α n)
    {k : ℕ} {Γ : Context language k} (ρ : α ⊕ Fin n → BallTerm Γ (2 : ℚ≥0)) :
    UniformlyDefinable.{u} (translate φ ρ) := by
  induction φ generalizing k with
  | falsum => exact uniformlyDefinable_formula (.constant trueValue)
  | equal t u => exact uniformlyDefinable_flip _ (uniformlyDefinable_formula _)
  | rel r t =>
    cases r
    exact uniformlyDefinable_formula _
  | imp p q hp hq =>
    let P (i : Fin 2) : BanachPredicate.{u} Γ := ![translate p ρ, translate q ρ] i
    have h : ∀ i, UniformlyDefinable.{u} (P i) := by
      intro i
      fin_cases i
      · exact hp ρ
      · exact hq ρ
    exact uniformlyDefinable_connective implicationGate P h
  | all p hp => exact uniformlyDefinable_restrictedInf _ (hp (underAll ρ))

/-- Formula translation is unchanged by a carrier isomorphism, including
when the source and target live in different universes. -/
theorem translate_isomorphism {α : Type*} {n : ℕ} (φ : G.BoundedFormula α n)
    {k : ℕ} {Γ : Context language k} (ρ : α ⊕ Fin n → BallTerm Γ (2 : ℚ≥0))
    {M : SecondBallModel.{u}} {N : SecondBallModel.{v}}
    (f : Isomorphism M.pre N.pre) (a : M.pre.Assignment Γ) :
    translate φ ρ M a = translate φ ρ N (f.toEmbedding.mapAssignment a) := by
  let g := ElementaryEmbedding.ofIsomorphism f
  induction φ generalizing k with
  | falsum => rfl
  | equal t s =>
    exact congrArg flip (g.map_formula (applyPair deltaFormula (interpretTerm ρ t) (interpretTerm ρ s)) a)
  | rel r t =>
    cases r
    exact g.map_formula (applyPair muFormula (interpretTerm ρ (t 0)) (interpretTerm ρ (t 1))) a
  | imp p q hp hq =>
    change max (flip (translate p ρ M a)) (translate q ρ M a) = _
    rw [hp ρ a, hq ρ a]
    rfl
  | all p hp =>
    let P (e : Edge N) := translate p (underAll ρ) N
      (secondCons N.pre e.val (f.toEmbedding.mapAssignment a))
    change (⨅ e : Edge M, translate p (underAll ρ) M (secondCons M.pre e.val a)) = ⨅ e, P e
    rw [← (mapEdge_surjective f).iInf_comp P]
    apply congrArg iInf
    funext e
    rw [hp (underAll ρ)]
    congr 1
    funext j
    cases j using Fin.cases <;> rfl

abbrev classOfEdge (M : SecondBallModel.{u}) (e : Edge M) : IntrinsicSignClass M :=
  Quotient.mk (intrinsicSignSetoid M) e

def bit (p : Prop) : TruthValue := if p then falseValue else trueValue

private theorem bit_imp (p q : Prop) : max (flip (bit p)) (bit q) = bit (p → q) := by
  by_cases hp : p <;> by_cases hq : q <;>
    apply Subtype.ext <;> norm_num [bit, hp, hq, flip, max_def, trueValue, falseValue]

private theorem bit_from_discrete (a : TruthValue) (h : (a : ℝ) = 0 ∨ (a : ℝ) = 1) :
    a = bit ((a : ℝ) = 1) := by
  rcases h with h | h <;> apply Subtype.ext <;> norm_num [bit, h]

private def valueOfTerm {α A : Type*} (v : α → A) : G.Term α → A
  | .var i => v i
  | .func f _ => nomatch f

private theorem eval_interpretTerm {α : Type*} {k : ℕ} {Γ : Context language k}
    (ρ : α → BallTerm Γ (2 : ℚ≥0)) (M : SecondBallModel.{u}) (a : M.pre.Assignment Γ)
    (e : α → Edge M) (h : ∀ i, (ρ i).realize M.pre a = (e i).val) (t : G.Term α) :
    (interpretTerm ρ t).realize M.pre a = (valueOfTerm e t).val := by
  cases t with
  | var i => exact h i
  | func f _ => exact nomatch f

private theorem underAll_assignment {α : Type*} {n k : ℕ} {Γ : Context language k}
    (ρ : α ⊕ Fin n → BallTerm Γ (2 : ℚ≥0)) (M : SecondBallModel.{u})
    (a : M.pre.Assignment Γ) (v : α → Edge M) (xs : Fin n → Edge M) (e : Edge M)
    (h : ∀ i, (ρ i).realize M.pre a = (Sum.elim v xs i).val)
    (i : α ⊕ Fin (n + 1)) :
    ((underAll ρ) i).realize M.pre (secondCons M.pre e.val a) =
      (Sum.elim v (Fin.snoc xs e) i).val := by
  cases i with
  | inl i =>
    exact (ContinuousLogic.Term.realize_rename_weaken _ M.pre _ e.val a).trans (h (.inl i))
  | inr i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [underAll, Sum.elim_inr, Fin.snoc_last]
      rfl
    · simp only [underAll, Sum.elim_inr, Fin.snoc_castSucc]
      exact (ContinuousLogic.Term.realize_rename_weaken _ M.pre _ e.val a).trans (h (.inr j))

private theorem class_term_eval {α : Type*} (M : SecondBallModel.{u}) (e : α → Edge M)
    (t : G.Term α) : t.realize (classOfEdge M ∘ e) = classOfEdge M (valueOfTerm e t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact nomatch f

/-- Agreement for all assignments of edge representatives, including quantifiers. -/
theorem translate_agrees {α : Type*} {n : ℕ} (φ : G.BoundedFormula α n)
    {k : ℕ} {Γ : Context language k} (ρ : α ⊕ Fin n → BallTerm Γ (2 : ℚ≥0))
    (M : SecondBallModel.{u}) (a : M.pre.Assignment Γ)
    (v : α → Edge M) (xs : Fin n → Edge M)
    (h : ∀ i, (ρ i).realize M.pre a = (Sum.elim v xs i).val) :
    translate φ ρ M a = bit (φ.Realize (classOfEdge M ∘ v) (classOfEdge M ∘ xs)) := by
  induction φ generalizing k with
  | falsum => simp [translate, bit, FirstOrder.Language.BoundedFormula.Realize]
  | equal t u =>
    let e := Sum.elim v xs
    let x := valueOfTerm e t
    let y := valueOfTerm e u
    change flip ((applyPair deltaFormula (interpretTerm ρ t) (interpretTerm ρ u)).realize M.pre a) =
      bit ((t.realize (Sum.elim (classOfEdge M ∘ v) (classOfEdge M ∘ xs))) =
        (u.realize (Sum.elim (classOfEdge M ∘ v) (classOfEdge M ∘ xs))))
    have hs : Sum.elim (classOfEdge M ∘ v) (classOfEdge M ∘ xs) = classOfEdge M ∘ e := by
      funext i; cases i <;> rfl
    rw [eval_applyPair, eval_interpretTerm ρ M a e h t, eval_interpretTerm ρ M a e h u,
      hs, class_term_eval, class_term_eval]
    have hzero := intrinsicDelta_eq_zero M (classOfEdge M x) (classOfEdge M y)
    change (atomValue deltaFormula M.pre x.val y.val : ℝ) = 0 ↔ _ at hzero
    have hd : (atomValue deltaFormula M.pre x.val y.val : ℝ) = 0 ∨
        (atomValue deltaFormula M.pre x.val y.val : ℝ) = 1 :=
      deltaFormula_discrete_on_edges M x y
    rcases hd with hd | hd <;> apply Subtype.ext
    · have hxy := hzero.mp hd
      change 1 - (atomValue deltaFormula M.pre x.val y.val : ℝ) =
        (bit (classOfEdge M x = classOfEdge M y) : ℝ)
      simp [hd, bit, hxy]
    · have hxy : classOfEdge M x ≠ classOfEdge M y := fun he => by
        have hz := hzero.mpr he
        linarith
      change 1 - (atomValue deltaFormula M.pre x.val y.val : ℝ) =
        (bit (classOfEdge M x = classOfEdge M y) : ℝ)
      simp [hd, bit, hxy]
  | rel r t =>
    cases r
    let e := Sum.elim v xs
    let x := valueOfTerm e (t 0)
    let y := valueOfTerm e (t 1)
    change (applyPair muFormula (interpretTerm ρ (t 0)) (interpretTerm ρ (t 1))).realize M.pre a = _
    rw [eval_applyPair, eval_interpretTerm ρ M a e h (t 0), eval_interpretTerm ρ M a e h (t 1)]
    have hs : Sum.elim (classOfEdge M ∘ v) (classOfEdge M ∘ xs) = classOfEdge M ∘ e := by
      funext i; cases i <;> rfl
    change atomValue muFormula M.pre x.val y.val =
      bit ((intrinsicMu M ((t 0).realize (Sum.elim (classOfEdge M ∘ v) (classOfEdge M ∘ xs)))
        ((t 1).realize (Sum.elim (classOfEdge M ∘ v) (classOfEdge M ∘ xs))) : ℝ) = 1)
    rw [hs, class_term_eval, class_term_eval]
    exact bit_from_discrete _ (muFormula_discrete_on_edges M x y)
  | imp p q hp hq =>
    change max (flip (translate p ρ M a)) (translate q ρ M a) = _
    rw [hp ρ a xs h, hq ρ a xs h, bit_imp]
    rfl
  | all p hp =>
    let P (e : Edge M) := p.Realize (classOfEdge M ∘ v) (classOfEdge M ∘ Fin.snoc xs e)
    have htranslate (e : Edge M) :
        translate p (underAll ρ) M (secondCons M.pre e.val a) = bit (P e) :=
      hp (underAll ρ) (secondCons M.pre e.val a) (Fin.snoc xs e)
        (underAll_assignment ρ M a v xs e h)
    have hsnoc (e : Edge M) :
        classOfEdge M ∘ Fin.snoc xs e = Fin.snoc (classOfEdge M ∘ xs) (classOfEdge M e) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Function.comp_def]
      · simp [Function.comp_def]
    have hforall :
        (∀ e, P e) ↔ ∀ c : IntrinsicSignClass M,
          p.Realize (classOfEdge M ∘ v) (Fin.snoc (classOfEdge M ∘ xs) c) := by
      constructor
      · intro h c
        induction c using Quotient.inductionOn with
        | _ e =>
          have he := h e
          change p.Realize (classOfEdge M ∘ v) (classOfEdge M ∘ Fin.snoc xs e) at he
          rw [hsnoc] at he
          exact he
      · intro h e
        change p.Realize (classOfEdge M ∘ v) (classOfEdge M ∘ Fin.snoc xs e)
        rw [hsnoc]
        exact h (classOfEdge M e)
    change (⨅ e : Edge M, translate p (underAll ρ) M (secondCons M.pre e.val a)) =
      bit (∀ c : IntrinsicSignClass M,
        p.Realize (classOfEdge M ∘ v) (Fin.snoc (classOfEdge M ∘ xs) c))
    rw [← hforall]
    simp_rw [htranslate]
    by_cases hall : ∀ e, P e
    · simp [bit, hall]
    · obtain ⟨e, he⟩ := not_forall.mp hall
      rw [bit, if_neg hall]
      change (⨅ e, bit (P e)) = (⊥ : TruthValue)
      apply le_antisymm _ bot_le
      have hb : bit (P e) = (⊥ : TruthValue) := if_neg he
      exact (iInf_le (fun e => bit (P e)) e).trans_eq hb

end
end YTheoryNIP.IntrinsicFormula
