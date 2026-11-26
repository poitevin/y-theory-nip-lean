import ContinuousLogic.ReducedProduct
import ContinuousLogic.Elementary.Completion
import ContinuousLogic.Theory

/-!
# Łoś's theorem for many-sorted metric reduced products

Term evaluation in the raw product is coordinatewise.  Formula evaluation is
the ultralimit of the coordinate values; the quantified cases use arbitrary
choice families and the dependent supremum/infimum ultralimit theorems.  The
generic elementary separation and completion embeddings then transport the
result to the separated and completed products.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped NNReal Topology

universe u v w x y κ μ

namespace ReducedProduct

variable {L : Signature.{u, v, w}} {ι : Type κ}
  (U : Ultrafilter ι) (M : ι → Prestructure.{u, v, w, x} L)

/-- Evaluation of a term in the raw reduced product is represented
coordinatewise. -/
theorem term_realize_coordinate {arity : ℕ} {domain : Context L arity}
    {sort : L.SortType} (term : Term L domain sort)
    (a : (rawPrestructure U M).Assignment domain) (i : ι) :
    term.realize (rawPrestructure U M) a i =
      term.realize (M i) (coordinateAssignment U M a i) := by
  induction term with
  | «variable» var =>
      cases var
      rfl
  | func symbol arguments induction =>
      simp only [Term.realize, rawPrestructure, functionInterpretation]
      apply congrArg ((M i).functionInterpretation symbol)
      funext j
      exact induction j

/-- Normalized coordinate distances converge to the normalized distance of
representatives. -/
theorem tendsto_coordinateNormalizedDistance (sort : L.SortType)
    (a b : Representative U M sort) :
    Tendsto
      (fun i ↦ normalizedDistance (M i) sort (a i) (b i)) U
      (𝓝 (normalizedDistance (rawPrestructure U M) sort a b)) := by
  rw [tendsto_subtype_rng]
  simp only [normalizedDistance_coe, NNReal.coe_div]
  exact (continuous_subtype_val.continuousAt.tendsto.comp
    (tendsto_coordinateNNDist U M sort a b)).div_const
      (L.metricBound sort : ℝ)

/-- Łoś's theorem on representatives: every formula value in the raw reduced
product is the truth-value ultralimit of its coordinate values. -/
theorem formula_realize_raw {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain)
    (a : (rawPrestructure U M).Assignment domain) :
    formula.realize (rawPrestructure U M) a =
      TruthValue.ultralimit U fun i ↦
        formula.realize (M i) (coordinateAssignment U M a i) := by
  induction formula with
  | distance left right =>
      symm
      apply Ultralimit.eq_of_tendsto
      convert tendsto_coordinateNormalizedDistance U M _
        (left.realize (rawPrestructure U M) a)
        (right.realize (rawPrestructure U M) a) using 1
      funext i
      simp only [Formula.realize, term_realize_coordinate]
  | predicate symbol arguments =>
      change TruthValue.ultralimit U (fun i ↦
          (M i).predicateInterpretation symbol
            (coordinateAssignment U M
              (fun j ↦ (arguments j).realize (rawPrestructure U M) a) i)) =
        TruthValue.ultralimit U (fun i ↦
          (M i).predicateInterpretation symbol
            (fun j ↦ (arguments j).realize (M i)
              (coordinateAssignment U M a i)))
      congr 1
      funext i
      apply congrArg ((M i).predicateInterpretation symbol)
      funext j
      exact term_realize_coordinate U M (arguments j) a i
  | constant value =>
      exact (Ultralimit.const U value).symm
  | connective gate children induction =>
      calc
        gate (fun j ↦ (children j).realize (rawPrestructure U M) a) =
            gate (fun j ↦ TruthValue.ultralimit U fun i ↦
              (children j).realize (M i)
                (coordinateAssignment U M a i)) := by
          apply congrArg gate
          funext j
          exact induction j a
        _ = TruthValue.ultralimit U (fun i ↦
              gate (fun j ↦ (children j).realize (M i)
                (coordinateAssignment U M a i))) :=
          (ultralimit_connective U gate fun j i ↦
            (children j).realize (M i)
              (coordinateAssignment U M a i)).symm
  | iSup sort body induction =>
      calc
        (⨆ value : Representative U M sort,
            body.realize (rawPrestructure U M) (Fin.cons value a)) =
            ⨆ choices : (i : ι) → (M i).Carrier sort,
              TruthValue.ultralimit U fun i ↦
                body.realize (M i)
                  (Fin.cons (choices i) (coordinateAssignment U M a i)) := by
          apply iSup_congr
          intro choices
          rw [induction (Fin.cons choices a)]
          apply congrArg (TruthValue.ultralimit U)
          funext i
          apply congrArg (body.realize (M i))
          exact coordinateAssignment_cons U M choices a i
        _ = TruthValue.ultralimit U (fun i ↦
              ⨆ value : (M i).Carrier sort,
                body.realize (M i)
                  (Fin.cons value (coordinateAssignment U M a i))) :=
          TruthValue.ultralimit_iSup_families U fun i value ↦
            body.realize (M i)
              (Fin.cons value (coordinateAssignment U M a i))
  | iInf sort body induction =>
      calc
        (⨅ value : Representative U M sort,
            body.realize (rawPrestructure U M) (Fin.cons value a)) =
            ⨅ choices : (i : ι) → (M i).Carrier sort,
              TruthValue.ultralimit U fun i ↦
                body.realize (M i)
                  (Fin.cons (choices i) (coordinateAssignment U M a i)) := by
          apply iInf_congr
          intro choices
          rw [induction (Fin.cons choices a)]
          apply congrArg (TruthValue.ultralimit U)
          funext i
          apply congrArg (body.realize (M i))
          exact coordinateAssignment_cons U M choices a i
        _ = TruthValue.ultralimit U (fun i ↦
              ⨅ value : (M i).Carrier sort,
                body.realize (M i)
                  (Fin.cons value (coordinateAssignment U M a i))) :=
          TruthValue.ultralimit_iInf_families U fun i value ↦
            body.realize (M i)
              (Fin.cons value (coordinateAssignment U M a i))

/-- Łoś's theorem in the separated metric reduced product, stated on the
canonical images of representative assignments. -/
theorem formula_realize_reduced {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain)
    (a : (rawPrestructure U M).Assignment domain) :
    formula.realize (reducedProduct U M).toPrestructure
        ((rawPrestructure U M).separationEmbedding.mapAssignment a) =
      TruthValue.ultralimit U fun i ↦
        formula.realize (M i) (coordinateAssignment U M a i) := by
  calc
    _ = formula.realize (rawPrestructure U M) a := by
      symm
      simpa only [reducedProduct] using
        (rawPrestructure U M).separationEmbedding_isElementary formula a
    _ = _ := formula_realize_raw U M formula a

/-- Łoś's theorem for an arbitrary assignment in the separated reduced
product, using its canonical chosen representatives. -/
theorem formula_realize_reducedAssignment {arity : ℕ}
    {domain : Context L arity} (formula : Formula L domain)
    (a : (reducedProduct U M).toPrestructure.Assignment domain) :
    formula.realize (reducedProduct U M).toPrestructure a =
      TruthValue.ultralimit U fun i ↦
        formula.realize (M i)
          (coordinateAssignment U M (reducedAssignmentOut U M a) i) := by
  calc
    _ = formula.realize (reducedProduct U M).toPrestructure
          ((rawPrestructure U M).separationEmbedding.mapAssignment
            (reducedAssignmentOut U M a)) := by
      apply congrArg (formula.realize (reducedProduct U M).toPrestructure)
      exact (separationEmbedding_mapAssignment_reducedAssignmentOut U M a).symm
    _ = _ := formula_realize_reduced U M formula (reducedAssignmentOut U M a)

/-- Łoś's theorem in the completed metric reduced product, stated on the
canonical images of representative assignments. -/
theorem formula_realize_completed {arity : ℕ} {domain : Context L arity}
    (formula : Formula L domain)
    (a : (rawPrestructure U M).Assignment domain) :
    formula.realize (completedReducedProduct U M).toPrestructure
        ((rawPrestructure U M).completionEmbedding.mapAssignment a) =
      TruthValue.ultralimit U fun i ↦
        formula.realize (M i) (coordinateAssignment U M a i) := by
  calc
    _ = formula.realize (rawPrestructure U M) a := by
      symm
      simpa only [completedReducedProduct] using
        (rawPrestructure U M).completionEmbedding_isElementary formula a
    _ = _ := formula_realize_raw U M formula a

/-- Sentence values in the raw reduced product are coordinate ultralimits. -/
theorem sentenceValue_raw (sentence : Formula.Sentence L) :
    Formula.sentenceValue sentence (rawPrestructure U M) =
      TruthValue.ultralimit U fun i ↦
        Formula.sentenceValue sentence (M i) := by
  let empty : (rawPrestructure U M).Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  calc
    _ = sentence.realize (rawPrestructure U M) empty := by
      apply congrArg (sentence.realize (rawPrestructure U M))
      funext i
      exact Fin.elim0 i
    _ = TruthValue.ultralimit U (fun i ↦
          sentence.realize (M i) (coordinateAssignment U M empty i)) :=
      formula_realize_raw U M sentence empty
    _ = _ := by
      apply congrArg (TruthValue.ultralimit U)
      funext i
      apply congrArg (sentence.realize (M i))
      funext j
      exact Fin.elim0 j

/-- Sentence values in the separated reduced product are coordinate
ultralimits. -/
theorem sentenceValue_reduced (sentence : Formula.Sentence L) :
    Formula.sentenceValue sentence (reducedProduct U M).toPrestructure =
      TruthValue.ultralimit U fun i ↦
        Formula.sentenceValue sentence (M i) := by
  let empty : (rawPrestructure U M).Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  calc
    _ = sentence.realize (reducedProduct U M).toPrestructure
          ((rawPrestructure U M).separationEmbedding.mapAssignment empty) := by
      apply congrArg (sentence.realize (reducedProduct U M).toPrestructure)
      funext i
      exact Fin.elim0 i
    _ = TruthValue.ultralimit U (fun i ↦
          sentence.realize (M i) (coordinateAssignment U M empty i)) :=
      formula_realize_reduced U M sentence empty
    _ = _ := by
      apply congrArg (TruthValue.ultralimit U)
      funext i
      apply congrArg (sentence.realize (M i))
      funext j
      exact Fin.elim0 j

/-- Sentence values in the completed reduced product are coordinate
ultralimits. -/
theorem sentenceValue_completed (sentence : Formula.Sentence L) :
    Formula.sentenceValue sentence (completedReducedProduct U M).toPrestructure =
      TruthValue.ultralimit U fun i ↦
        Formula.sentenceValue sentence (M i) := by
  let empty : (rawPrestructure U M).Assignment (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  calc
    _ = sentence.realize (completedReducedProduct U M).toPrestructure
          ((rawPrestructure U M).completionEmbedding.mapAssignment empty) := by
      apply congrArg (sentence.realize (completedReducedProduct U M).toPrestructure)
      funext i
      exact Fin.elim0 i
    _ = TruthValue.ultralimit U (fun i ↦
          sentence.realize (M i) (coordinateAssignment U M empty i)) :=
      formula_realize_completed U M sentence empty
    _ = _ := by
      apply congrArg (TruthValue.ultralimit U)
      funext i
      apply congrArg (sentence.realize (M i))
      funext j
      exact Fin.elim0 j

section Diagonal

variable (N : Prestructure.{u, v, w, x} L)

/-- The raw diagonal embedding is elementary.  This is the constant-family
specialization of Łoś's theorem. -/
theorem diagonalRaw_isElementary : (diagonalRaw U N).IsElementary := by
  intro arity domain formula a
  calc
    formula.realize N a =
        TruthValue.ultralimit U (fun _ : ι ↦ formula.realize N a) :=
      (Ultralimit.const U (formula.realize N a)).symm
    _ = TruthValue.ultralimit U (fun i ↦
          formula.realize N
            (coordinateAssignment U (fun _ : ι ↦ N)
              ((diagonalRaw U N).mapAssignment a) i)) := by
      apply congrArg (TruthValue.ultralimit U)
      funext i
      rw [coordinateAssignment_diagonalRaw_mapAssignment]
    _ = formula.realize (rawPrestructure U (fun _ : ι ↦ N))
          ((diagonalRaw U N).mapAssignment a) :=
      (formula_realize_raw U (fun _ : ι ↦ N) formula
        ((diagonalRaw U N).mapAssignment a)).symm

/-- The raw diagonal map packaged as an elementary embedding. -/
noncomputable def diagonalRawElementaryEmbedding :
    ElementaryEmbedding N (rawPrestructure U (fun _ : ι ↦ N)) where
  toEmbedding := diagonalRaw U N
  map_formula := diagonalRaw_isElementary U N

/-- The diagonal embedding into the separated reduced product is elementary. -/
theorem diagonalReduced_isElementary :
    (diagonalReduced U N).IsElementary := by
  intro arity domain formula a
  change formula.realize N a =
    formula.realize (rawPrestructure U (fun _ : ι ↦ N)).separation.toPrestructure
      (((rawPrestructure U (fun _ : ι ↦ N)).separationEmbedding.comp
        (diagonalRaw U N)).mapAssignment a)
  calc
    _ = formula.realize (rawPrestructure U (fun _ : ι ↦ N))
          ((diagonalRaw U N).mapAssignment a) :=
      diagonalRaw_isElementary U N formula a
    _ = formula.realize
          (rawPrestructure U (fun _ : ι ↦ N)).separation.toPrestructure
          ((rawPrestructure U (fun _ : ι ↦ N)).separationEmbedding.mapAssignment
            ((diagonalRaw U N).mapAssignment a)) :=
      (rawPrestructure U (fun _ : ι ↦ N)).separationEmbedding_isElementary
        formula ((diagonalRaw U N).mapAssignment a)
    _ = _ := rfl

/-- The diagonal map into the separated reduced product, packaged as an
elementary embedding. -/
noncomputable def diagonalReducedElementaryEmbedding :
    ElementaryEmbedding N
      (reducedProduct U (fun _ : ι ↦ N)).toPrestructure where
  toEmbedding := diagonalReduced U N
  map_formula := diagonalReduced_isElementary U N

/-- The diagonal embedding into the completed reduced product is elementary. -/
theorem diagonalCompleted_isElementary :
    (diagonalCompleted U N).IsElementary := by
  intro arity domain formula a
  change formula.realize N a =
    formula.realize (rawPrestructure U (fun _ : ι ↦ N)).completion.toPrestructure
      (((rawPrestructure U (fun _ : ι ↦ N)).completionEmbedding.comp
        (diagonalRaw U N)).mapAssignment a)
  calc
    _ = formula.realize (rawPrestructure U (fun _ : ι ↦ N))
          ((diagonalRaw U N).mapAssignment a) :=
      diagonalRaw_isElementary U N formula a
    _ = formula.realize
          (rawPrestructure U (fun _ : ι ↦ N)).completion.toPrestructure
          ((rawPrestructure U (fun _ : ι ↦ N)).completionEmbedding.mapAssignment
            ((diagonalRaw U N).mapAssignment a)) :=
      (rawPrestructure U (fun _ : ι ↦ N)).completionEmbedding_isElementary
        formula ((diagonalRaw U N).mapAssignment a)
    _ = _ := rfl

/-- The diagonal map into the completed reduced product, packaged as an
elementary embedding. -/
noncomputable def diagonalCompletedElementaryEmbedding :
    ElementaryEmbedding N
      (completedReducedProduct U (fun _ : ι ↦ N)).toPrestructure where
  toEmbedding := diagonalCompleted U N
  map_formula := diagonalCompleted_isElementary U N

end Diagonal

/-- If separated metric ultrapowers are isomorphic, their factor structures
are elementarily equivalent. -/
theorem elementarilyEquivalent_of_isomorphic_reducedPowers
    {κ' : Type μ} (V : Ultrafilter κ')
    (N : Prestructure.{u, v, w, x} L)
    (P : Prestructure.{u, v, w, y} L)
    (equiv : Isomorphism
      (reducedProduct U (fun _ : ι ↦ N)).toPrestructure
      (reducedProduct V (fun _ : κ' ↦ P)).toPrestructure) :
    ElementarilyEquivalent N P := by
  intro sentence
  calc
    Formula.sentenceValue sentence N =
        Formula.sentenceValue sentence
          (reducedProduct U (fun _ : ι ↦ N)).toPrestructure :=
      (diagonalReducedElementaryEmbedding U N).sentenceValue_eq sentence
    _ = Formula.sentenceValue sentence
          (reducedProduct V (fun _ : κ' ↦ P)).toPrestructure :=
      (ElementaryEmbedding.ofIsomorphism equiv).sentenceValue_eq sentence
    _ = Formula.sentenceValue sentence P :=
      ((diagonalReducedElementaryEmbedding V P).sentenceValue_eq sentence).symm

/-- The analogous elementary-equivalence conclusion for isomorphic completed
metric ultrapowers. -/
theorem elementarilyEquivalent_of_isomorphic_completedPowers
    {κ' : Type μ} (V : Ultrafilter κ')
    (N : Prestructure.{u, v, w, x} L)
    (P : Prestructure.{u, v, w, y} L)
    (equiv : Isomorphism
      (completedReducedProduct U (fun _ : ι ↦ N)).toPrestructure
      (completedReducedProduct V (fun _ : κ' ↦ P)).toPrestructure) :
    ElementarilyEquivalent N P := by
  intro sentence
  calc
    Formula.sentenceValue sentence N =
        Formula.sentenceValue sentence
          (completedReducedProduct U (fun _ : ι ↦ N)).toPrestructure :=
      (diagonalCompletedElementaryEmbedding U N).sentenceValue_eq sentence
    _ = Formula.sentenceValue sentence
          (completedReducedProduct V (fun _ : κ' ↦ P)).toPrestructure :=
      (ElementaryEmbedding.ofIsomorphism equiv).sentenceValue_eq sentence
    _ = Formula.sentenceValue sentence P :=
      ((diagonalCompletedElementaryEmbedding V P).sentenceValue_eq sentence).symm

end ReducedProduct

end

end ContinuousLogic
