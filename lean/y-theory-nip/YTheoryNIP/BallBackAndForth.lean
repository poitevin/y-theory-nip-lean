import YTheoryNIP.IntrinsicFormula
import ContinuousLogic.Morphisms
import ContinuousLogic.Examples.BanachBallElementary

namespace YTheoryNIP.Alignment

open ContinuousLogic IntrinsicFormula

universe u v

abbrev BallStructure := Prestructure.{0,0,0,u} language

variable {M : BallStructure.{u}} {N : BallStructure.{v}}

structure Position (M : BallStructure.{u}) (N : BallStructure.{v}) where
  P : BallStructure.{u}
  left : Embedding P M
  right : Embedding P N

variable (positions : Set (Position M N))

/-- Insert a point of the specified sort at the front of an assignment. -/
def cons {P : BallStructure} {n : ℕ} {Γ : Context language n}
    (r : language.SortType) (x : P.Carrier r) (a : P.Assignment Γ) :
    P.Assignment (Context.cons r Γ) :=
  Fin.cons x a

def Matched {n : ℕ} {Γ : Context language n} (a : M.Assignment Γ) (b : N.Assignment Γ) : Prop :=
  ∃ p ∈ positions, ∃ c : p.P.Assignment Γ, a = p.left.mapAssignment c ∧ b = p.right.mapAssignment c

theorem matched_cons_of_extension {s t : Position M N} (ht : t ∈ positions)
    {n : ℕ} {Γ : Context language n} (c : s.P.Assignment Γ) (c' : t.P.Assignment Γ)
    {r : language.SortType} (x : t.P.Carrier r)
    (hl : s.left.mapAssignment c = t.left.mapAssignment c')
    (hr : s.right.mapAssignment c = t.right.mapAssignment c') :
    Matched positions (Γ := Context.cons r Γ) (Fin.cons (t.left r x) (s.left.mapAssignment c))
      (Fin.cons (t.right r x) (s.right.mapAssignment c)) := by
  refine ⟨t, ht, Fin.cons x c', ?_, ?_⟩
  · rw [Embedding.mapAssignment_cons]
    funext i
    exact Fin.cases rfl (fun k => congrFun hl k) i
  · rw [Embedding.mapAssignment_cons]
    funext i
    exact Fin.cases rfl (fun k => congrFun hr k) i

theorem matched_cons_of_commuting {s t : Position M N} (ht : t ∈ positions)
    {n : ℕ} {Γ : Context language n} (c : s.P.Assignment Γ)
    {r : language.SortType} (x : t.P.Carrier r)
    (f : ∀ r, s.P.Carrier r → t.P.Carrier r)
    (hl : ∀ r y, s.left r y = t.left r (f r y))
    (hr : ∀ r y, s.right r y = t.right r (f r y)) :
    Matched positions (cons r (t.left r x) (s.left.mapAssignment c))
      (cons r (t.right r x) (s.right.mapAssignment c)) := by
  exact matched_cons_of_extension positions ht c (fun i => f (Γ i) (c i)) x
    (funext fun i => hl (Γ i) (c i)) (funext fun i => hr (Γ i) (c i))

theorem matched_cons_congr_left {n : ℕ} {Γ : Context language n}
    (r : language.SortType) {x x' : M.Carrier r} (h : x = x')
    {y : N.Carrier r} {a : M.Assignment Γ} {b : N.Assignment Γ}
    (hm : Matched positions (cons r x a) (cons r y b)) :
    Matched positions (cons r x' a) (cons r y b) :=
  h ▸ hm

section SubmoduleBalls

open ContinuousLogic.Examples
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P Q : Submodule ℝ E) (r : ℚ≥0)

/-- Regard a ball point in one submodule as a ball point in another. -/
def changeSubmodule (x : RationalNormBall ↥P r) (h : x.val.val ∈ Q) :
    RationalNormBall ↥Q r :=
  ⟨⟨x.val.val,h⟩,x.property⟩

theorem changeSubmodule_forget (x : RationalNormBall ↥P r) (h : x.val.val ∈ Q) :
    rationalNormBallMap Q.subtypeₗᵢ r (changeSubmodule P Q r x h) =
      rationalNormBallMap P.subtypeₗᵢ r x := by
  apply Subtype.ext
  rfl

end SubmoduleBalls

def Forth : Prop :=
  ∀ {n : ℕ} {Γ : Context language n} {a : M.Assignment Γ} {b : N.Assignment Γ},
    Matched positions a b → ∀ r,
    Dense {x : M.Carrier r | ∃ y : N.Carrier r, Matched positions (Γ := Context.cons r Γ) (Fin.cons x a) (Fin.cons y b)}

def Back : Prop :=
  ∀ {n : ℕ} {Γ : Context language n} {a : M.Assignment Γ} {b : N.Assignment Γ},
    Matched positions a b → ∀ r,
    Dense {y : N.Carrier r | ∃ x : M.Carrier r, Matched positions (Γ := Context.cons r Γ) (Fin.cons x a) (Fin.cons y b)}

private theorem continuous_at_quantifier {P : Prestructure language}
    {n : ℕ} {Γ : Context language n} {r : language.SortType}
    (φ : Formula language (Context.cons r Γ)) (a : P.Assignment Γ) :
    Continuous (fun x : P.Carrier r => φ.realize P (Fin.cons x a)) := by
  apply (φ.realize_uniformContinuous P).continuous.comp
  apply continuous_pi
  intro i
  exact Fin.cases continuous_id (fun _ => continuous_const) i

private theorem supremum_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → TruthValue) (g : Z → TruthValue) (hf : Continuous f) (hg : Continuous g)
    (h₁ : Dense {x | ∃ z, f x = g z}) (h₂ : Dense {z | ∃ x, f x = g z}) :
    (⨆ x, f x) = ⨆ z, g z := by
  apply le_antisymm <;> apply iSup_le
  · intro x
    apply isClosed_property h₁.denseRange_val (isClosed_Iic.preimage hf) _ x
    rintro ⟨_,z,hz⟩
    exact hz.le.trans (le_iSup g z)
  · intro z
    apply isClosed_property h₂.denseRange_val (isClosed_Iic.preimage hg) _ z
    rintro ⟨_,x,hx⟩
    exact hx.ge.trans (le_iSup f x)

private theorem infimum_eq {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → TruthValue) (g : Z → TruthValue) (hf : Continuous f) (hg : Continuous g)
    (h₁ : Dense {x | ∃ z, f x = g z}) (h₂ : Dense {z | ∃ x, f x = g z}) :
    (⨅ x, f x) = ⨅ z, g z := by
  apply le_antisymm <;> apply le_iInf
  · intro z
    apply isClosed_property h₂.denseRange_val (isClosed_Ici.preimage hg) _ z
    rintro ⟨_,x,hx⟩
    exact (iInf_le f x).trans hx.le
  · intro x
    apply isClosed_property h₁.denseRange_val (isClosed_Ici.preimage hf) _ x
    rintro ⟨_,z,hz⟩
    exact (iInf_le g z).trans hz.ge

/-- A family of matched positions with dense extensions in each direction preserves formulas. -/
theorem realizes_eq (forth : Forth positions) (back : Back positions)
    {n : ℕ} {Γ : Context language n} (φ : Formula language Γ)
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (h : Matched positions a b) : φ.realize M a = φ.realize N b := by
  induction φ with
  | distance l r =>
    obtain ⟨p,_,c,rfl,rfl⟩ := h
    exact (Formula.realize_embedding_of_quantifierFree p.left (.distance l r) c).symm.trans
      (Formula.realize_embedding_of_quantifierFree p.right (.distance l r) c)
  | predicate s _ => cases s
  | constant _ => rfl
  | connective gate children ih =>
    simp only [Formula.realize]
    congr 1
    funext i
    exact ih i _ _ h
  | iSup r body ih =>
    simp only [Formula.realize]
    apply supremum_eq _ _ (continuous_at_quantifier body a) (continuous_at_quantifier body b)
    · apply (forth h r).mono
      intro x hx
      obtain ⟨y,hy⟩ := hx
      exact ⟨y, ih _ _ hy⟩
    · apply (back h r).mono
      intro y hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨x, ih _ _ hx⟩
  | iInf r body ih =>
    simp only [Formula.realize]
    apply infimum_eq _ _ (continuous_at_quantifier body a) (continuous_at_quantifier body b)
    · apply (forth h r).mono
      intro x hx
      obtain ⟨y,hy⟩ := hx
      exact ⟨y, ih _ _ hy⟩
    · apply (back h r).mono
      intro y hy
      obtain ⟨x,hx⟩ := hy
      exact ⟨x, ih _ _ hx⟩

end YTheoryNIP.Alignment
