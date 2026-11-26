import YTheoryNIP.NIPPatterns

/-! Finite diagrams transfer common-threshold IP patterns on arbitrary
finite tuples of rational ball sorts. -/

namespace YTheoryNIP.FiniteIPTransfer

open ContinuousLogic IntrinsicFormula NIPPatterns

noncomputable section

universe u

variable {m k n : ℕ} {Γ : Context language (m+k)}

private abbrev Label (n m k : ℕ) := (Fin n × Fin m) ⊕ (Finset (Fin n) × Fin k)

private def labelSort (Γ : Context language (m+k)) : Label n m k → language.SortType :=
  Sum.elim (fun p => Γ (p.2.castAdd k)) (fun p => Γ (p.2.natAdd m))

private abbrev enum (n m k : ℕ) := Fintype.equivFin (Label n m k)

private abbrev context (n : ℕ) (Γ : Context language (m+k)) :=
  labelSort (n := n) Γ ∘ (enum n m k).symm

private def namedTerm (Γ : Context language (m+k)) (i : Label n m k) :
    BallTerm (context n Γ) (labelSort Γ i) :=
  (congrArg (labelSort Γ) ((enum n m k).symm_apply_apply i)) ▸
    .variable (.ofIndex (enum n m k i))

private def pack (M : Prestructure.{0,0,0,u} language) (Γ : Context language (m+k))
    (w : ∀ i : Label n m k, M.Carrier (labelSort Γ i)) : M.Assignment (context n Γ) :=
  fun j => w ((enum n m k).symm j)

private theorem realize_cast (M : Prestructure.{0,0,0,u} language)
    {p : ℕ} {Δ : Context language p} {r s : language.SortType} (h : r = s)
    (t : BallTerm Δ r) (a : M.Assignment Δ) :
    (h ▸ t : BallTerm Δ s).realize M a = (h ▸ t.realize M a) := by
  subst s
  rfl

private theorem namedTerm_pack (M : Prestructure.{0,0,0,u} language)
    (w : ∀ i : Label n m k, M.Carrier (labelSort Γ i)) (i : Label n m k) :
    (namedTerm Γ i).realize M (pack M Γ w) = w i := by
  unfold namedTerm
  rw [realize_cast]
  have he {j l : Label n m k} (h : j = l) :
      (congrArg (labelSort Γ) h ▸ w j) = w l := by subst l; rfl
  exact he ((enum n m k).symm_apply_apply i)

private def substitution (row : Fin n) (pattern : Finset (Fin n)) :
    Term.Substitution Γ (context n Γ)
  | _, .ofIndex i => Fin.addCases
      (fun j => namedTerm Γ (.inl (row,j)))
      (fun j => namedTerm Γ (.inr (pattern,j))) i

private def boxRow (M : Prestructure.{0,0,0,u} language)
    (a : M.Assignment (context n Γ)) (i : Fin n) : Row M Γ :=
  fun j => (namedTerm Γ (.inl (i,j))).realize M a

private def boxParameter (M : Prestructure.{0,0,0,u} language)
    (a : M.Assignment (context n Γ)) (S : Finset (Fin n)) : Parameter M Γ :=
  fun j => (namedTerm Γ (.inr (S,j))).realize M a

private theorem eval_substitution (M : Prestructure.{0,0,0,u} language)
    (φ : Formula language Γ) (a : M.Assignment (context n Γ))
    (i : Fin n) (S : Finset (Fin n)) :
    ((φ.substitute (substitution i S)).realize M a : ℝ) =
      value M φ (boxRow M a i) (boxParameter M a S) := by
  rw [Formula.realize_substitute]
  apply congrArg (fun a => (φ.realize M a : ℝ))
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [substitution,Fin.addCases_left,join_left,boxRow]
    rfl
  · simp only [substitution,Fin.addCases_right,join_right,boxParameter]
    rfl

private def violation (r s : ℝ) (high : Bool) (t : ℝ) : ℝ :=
  if high then s-t else t-r

private def condition (φ : Formula language Γ) (r s : ℝ)
    (i : Fin n) (S : Finset (Fin n)) : Formula language (context n Γ) :=
  composeClamped (fun v : Fin 1 → TruthValue => violation r s (decide (i ∈ S)) (v 0 : ℝ))
    (by unfold violation; split <;> fun_prop) (fun _ => φ.substitute (substitution i S))

private theorem eval_condition (M : Prestructure.{0,0,0,u} language)
    (φ : Formula language Γ) (r s : ℝ) (a : M.Assignment (context n Γ))
    (i : Fin n) (S : Finset (Fin n)) :
    (condition φ r s i S).realize M a = encode
      (violation r s (decide (i ∈ S)) (value M φ (boxRow M a i) (boxParameter M a S))) := by
  rw [condition,eval_composeClamped]
  simp only [eval_substitution]

private def conditionEnum (n : ℕ) := Fintype.equivFin (Fin n × Finset (Fin n))

private def body (n : ℕ) (φ : Formula language Γ) (r s : ℝ) : Formula language (context n Γ) :=
  .connective (Connective.finiteSup _) (fun j =>
    let p := (conditionEnum n).symm j
    condition φ r s p.1 p.2)

private theorem condition_le_body (M : Prestructure.{0,0,0,u} language)
    (φ : Formula language Γ) (r s : ℝ) (a : M.Assignment (context n Γ))
    (i : Fin n) (S : Finset (Fin n)) :
    (condition φ r s i S).realize M a ≤ (body n φ r s).realize M a := by
  simp only [body,Formula.realize,Connective.finiteSup_apply]
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun j => (condition φ r s ((conditionEnum n).symm j).1
      ((conditionEnum n).symm j).2).realize M a) (Finset.mem_univ (conditionEnum n (i,S)))
  simpa only [Equiv.symm_apply_apply] using h

private theorem real_lt_of_encode_lt {v ε : ℝ} (hε : ε ≤ 1) (h : (encode v : ℝ) < ε) :
    v < ε := by
  change min 1 (max 0 v) < ε at h
  by_contra! hn
  exact (not_lt_of_ge (le_min hε (hn.trans (le_max_right _ _)))) h

/-- A fixed-gap finite IP pattern in any model of the complete theory
transfers to the concrete structure after shrinking the thresholds. -/
theorem transfer_finite_pattern
    (M : Prestructure.{0,0,0,u} language) (hM : theoryY.Models M)
    (φ : Formula language Γ) (n : ℕ) {r s γ : ℝ} (hγ : 0 < γ)
    (h : ∃ rows : Fin n → Row M Γ, NormFormula.IsIPPattern
      (fun i y => value M φ (rows i) y) r s) :
    ∃ rows : Fin n → Row concreteY Γ, NormFormula.IsIPPattern
      (fun i y => value concreteY φ (rows i) y) (r+γ) (s-γ) := by
  classical
  obtain ⟨rows,hrows⟩ := h
  choose params hp using hrows
  let w : ∀ i : Label n m k, M.Carrier (labelSort Γ i)
    | .inl (i,j) => rows i j
    | .inr (S,j) => params S j
  let a := pack M Γ w
  have hr (i : Fin n) : boxRow M a i = rows i := by
    funext j
    exact namedTerm_pack M w (.inl (i,j))
  have hc (S : Finset (Fin n)) : boxParameter M a S = params S := by
    funext j
    exact namedTerm_pack M w (.inr (S,j))
  let ψ := body n φ r s
  have hψ : ψ.realize M a = trueValue := by
    apply le_antisymm _ bot_le
    simp only [ψ,body,Formula.realize,Connective.finiteSup_apply]
    apply Finset.sup_le
    intro j _
    let p := (conditionEnum n).symm j
    change (condition φ r s p.1 p.2).realize M a ≤ trueValue
    rw [eval_condition,hr,hc]
    apply le_of_eq
    apply (encode_eq_trueValue_iff _).mpr
    by_cases hi : p.1 ∈ p.2
    · simpa [violation,hi,sub_nonpos] using (hp p.2).1 p.1 hi
    · simpa [violation,hi,sub_nonpos] using (hp p.2).2 p.1 hi
  let sentence := ψ.iInfAll (context n Γ)
  have hsentenceM : sentence.sentenceValue M = trueValue :=
    le_antisymm ((ψ.iInfAll_sentenceValue_le _ M a).trans_eq hψ) bot_le
  have hsentenceY : sentence.sentenceValue concreteY = trueValue :=
    (Theory.elementarilyEquivalent_of_models_completeTheory concreteY M hM sentence).trans hsentenceM
  let ε := min γ 1
  have hε : 0 < ε := lt_min hγ zero_lt_one
  obtain ⟨b,hb⟩ := ψ.exists_realize_lt_iInfAll_add (context n Γ) concreteY ε hε
  change (ψ.realize concreteY b : ℝ) < (sentence.sentenceValue concreteY : ℝ)+ε at hb
  rw [hsentenceY,trueValue_coe,zero_add] at hb
  refine ⟨boxRow concreteY b,fun S => ⟨boxParameter concreteY b S,?_,?_⟩⟩
  · intro i hi
    have hv := (show ((condition φ r s i S).realize concreteY b : ℝ) ≤
        (ψ.realize concreteY b : ℝ) from condition_le_body concreteY φ r s b i S).trans_lt hb
    rw [eval_condition] at hv
    have he := real_lt_of_encode_lt (min_le_right γ 1) hv
    simp only [violation,hi,decide_true,if_true] at he
    linarith [min_le_left γ 1]
  · intro i hi
    have hv := (show ((condition φ r s i S).realize concreteY b : ℝ) ≤
        (ψ.realize concreteY b : ℝ) from condition_le_body concreteY φ r s b i S).trans_lt hb
    rw [eval_condition] at hv
    have he := real_lt_of_encode_lt (min_le_right γ 1) hv
    simp only [violation,hi,decide_false,Bool.false_eq_true,if_false] at he
    linarith [min_le_left γ 1]

end
end YTheoryNIP.FiniteIPTransfer
