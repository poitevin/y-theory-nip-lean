import ContinuousLogic.FormulaDensity
import ContinuousLogic.Theory

/-!
# The approximate Tarski--Vaught test

An embedding is elementary exactly when every quantified infimum and supremum
in the codomain can be approximated arbitrarily closely by a witness in its
image.  Both quantifiers are treated directly because both are primitive in
the generic syntax.
-/

namespace ContinuousLogic

universe u v w x y z

/-- Equality of truth-value infima follows from pointwise agreement on an
image and arbitrarily close image witnesses for the larger infimum. -/
theorem iInf_eq_of_approximate_image {α β : Type*} [Nonempty α] [Nonempty β]
    (map : α → β) (small : α → TruthValue) (large : β → TruthValue)
    (hvalues : ∀ value, small value = large (map value))
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ value, (large (map value) : ℝ) <
        (↑(⨅ other, large other) : ℝ) + ε) :
    (⨅ value, small value) = ⨅ value, large value := by
  apply Subtype.ext
  simp only [Set.Icc.coe_iInf zero_le_one]
  apply le_antisymm
  · by_contra hle
    have hlt : (⨅ value, (large value : ℝ)) <
        ⨅ value, (small value : ℝ) := lt_of_not_ge hle
    let ε := ((⨅ value, (small value : ℝ)) -
      ⨅ value, (large value : ℝ)) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨value, hvalue⟩ := happrox ε hε
    simp only [Set.Icc.coe_iInf zero_le_one] at hvalue
    have hlower : (⨅ other, (small other : ℝ)) ≤ (small value : ℝ) :=
      ciInf_le (bddBelow_truthValueCoeRange small) value
    rw [hvalues value] at hlower
    dsimp [ε] at hvalue
    linarith
  · apply le_ciInf
    intro value
    rw [hvalues value]
    exact ciInf_le (bddBelow_truthValueCoeRange large) (map value)

/-- Equality of truth-value suprema follows from pointwise agreement on an
image and arbitrarily close image witnesses for the larger supremum. -/
theorem iSup_eq_of_approximate_image {α β : Type*} [Nonempty α] [Nonempty β]
    (map : α → β) (small : α → TruthValue) (large : β → TruthValue)
    (hvalues : ∀ value, small value = large (map value))
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ value, (↑(⨆ other, large other) : ℝ) <
        (large (map value) : ℝ) + ε) :
    (⨆ value, small value) = ⨆ value, large value := by
  apply Subtype.ext
  simp only [Set.Icc.coe_iSup zero_le_one]
  apply le_antisymm
  · apply ciSup_le
    intro value
    rw [hvalues value]
    exact le_ciSup (bddAbove_truthValueCoeRange large) (map value)
  · by_contra hle
    have hlt : (⨆ value, (small value : ℝ)) <
        ⨆ value, (large value : ℝ) := lt_of_not_ge hle
    let ε := ((⨆ value, (large value : ℝ)) -
      ⨆ value, (small value : ℝ)) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨value, hvalue⟩ := happrox ε hε
    simp only [Set.Icc.coe_iSup zero_le_one] at hvalue
    have hupper : (small value : ℝ) ≤ ⨆ other, (small other : ℝ) :=
      le_ciSup (bddAbove_truthValueCoeRange small) value
    rw [hvalues value] at hupper
    dsimp [ε] at hvalue
    linarith

/-- A choice of a dense family of assignments in every finite context.  The
index types are deliberately abstract: applications may use rational tuples,
terms evaluated at a distinguished tuple, or another canonical dense family. -/
structure DenseAssignmentPresentation {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) where
  Index : {arity : ℕ} → Context L arity → Type z
  point : ∀ {arity : ℕ} (Γ : Context L arity), Index Γ → M.Assignment Γ
  denseRange : ∀ {arity : ℕ} (Γ : Context L arity), DenseRange (point Γ)

namespace DenseAssignmentPresentation

/-- The tautological dense presentation by all assignments. -/
def self {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) :
    DenseAssignmentPresentation.{u, v, w, x, x} M where
  Index Γ := M.Assignment Γ
  point _ := id
  denseRange _ := denseRange_id

end DenseAssignmentPresentation

namespace Embedding

/-- Preservation of the rational formula fragment under every assignment. -/
def PreservesRationalFormulas {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N) : Prop :=
  ∀ {arity : ℕ} {Γ : Context L arity} (formula : RationalFormula L Γ)
    (assignment : M.Assignment Γ),
    formula.toFormula.realize M assignment =
      formula.toFormula.realize N (f.mapAssignment assignment)

/-- Preservation of rational formulas on the chosen dense assignments. -/
def PreservesRationalFormulasOnDenseAssignments
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (dense : DenseAssignmentPresentation.{u, v, w, x, z} M) : Prop :=
  ∀ {arity : ℕ} {Γ : Context L arity} (formula : RationalFormula L Γ)
    (index : dense.Index Γ),
    formula.toFormula.realize M (dense.point Γ index) =
      formula.toFormula.realize N
        (f.mapAssignment (dense.point Γ index))

/-- For one rational formula, equality on a dense assignment family extends
to every assignment by continuity of formula evaluation. -/
theorem rationalFormula_eq_of_denseAssignments
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (dense : DenseAssignmentPresentation.{u, v, w, x, z} M)
    {arity : ℕ} {Γ : Context L arity} (formula : RationalFormula L Γ)
    (heq : ∀ index : dense.Index Γ,
      formula.toFormula.realize M (dense.point Γ index) =
        formula.toFormula.realize N
          (f.mapAssignment (dense.point Γ index)))
    (assignment : M.Assignment Γ) :
    formula.toFormula.realize M assignment =
      formula.toFormula.realize N (f.mapAssignment assignment) := by
  have hfunctions := (dense.denseRange Γ).equalizer
    (formula.toFormula.realize_uniformContinuous M).continuous
    ((formula.toFormula.realize_uniformContinuous N).continuous.comp
      f.mapAssignment_continuous)
    (by
      funext index
      exact heq index)
  exact congr_fun hfunctions assignment

/-- Rational-formula preservation on dense assignments extends to rational
formula preservation on all assignments. -/
theorem preservesRationalFormulas_of_denseAssignments
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (dense : DenseAssignmentPresentation.{u, v, w, x, z} M)
    (heq : f.PreservesRationalFormulasOnDenseAssignments dense) :
    f.PreservesRationalFormulas := by
  intro arity Γ formula assignment
  exact f.rationalFormula_eq_of_denseAssignments dense formula
    (heq formula) assignment

/-- Approximate Tarski--Vaught witnesses for both primitive quantifiers. -/
def HasApproximateQuantifierWitnesses {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N) : Prop :=
  ∀ {arity : ℕ} {Γ : Context L arity} {sort : L.SortType}
    (body : Formula L (Context.cons sort Γ))
    (assignment : M.Assignment Γ) (ε : ℝ), 0 < ε →
    (∃ value : M.Carrier sort,
      (body.realize N
          (Fin.cons (f sort value) (f.mapAssignment assignment)) : ℝ) <
        ((Formula.iInf sort body).realize N
          (f.mapAssignment assignment) : ℝ) + ε) ∧
    (∃ value : M.Carrier sort,
      ((Formula.iSup sort body).realize N
          (f.mapAssignment assignment) : ℝ) <
        (body.realize N
          (Fin.cons (f sort value) (f.mapAssignment assignment)) : ℝ) + ε)

/-- Approximate quantifier witnesses restricted to the rational formula
fragment. -/
def HasApproximateRationalQuantifierWitnesses {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N) : Prop :=
  ∀ {arity : ℕ} {Γ : Context L arity} {sort : L.SortType}
    (body : RationalFormula L (Context.cons sort Γ))
    (assignment : M.Assignment Γ) (ε : ℝ), 0 < ε →
    (∃ value : M.Carrier sort,
      (body.toFormula.realize N
          (Fin.cons (f sort value) (f.mapAssignment assignment)) : ℝ) <
        ((Formula.iInf sort body.toFormula).realize N
          (f.mapAssignment assignment) : ℝ) + ε) ∧
    (∃ value : M.Carrier sort,
      ((Formula.iSup sort body.toFormula).realize N
          (f.mapAssignment assignment) : ℝ) <
        (body.toFormula.realize N
          (Fin.cons (f sort value) (f.mapAssignment assignment)) : ℝ) + ε)

/-- Exact preservation of rational formulas supplies the rational
approximate witnesses needed by Tarski--Vaught. -/
theorem hasApproximateRationalQuantifierWitnesses_of_preservesRationalFormulas
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (hpreserves : f.PreservesRationalFormulas) :
    f.HasApproximateRationalQuantifierWitnesses := by
  intro arity Γ sort body assignment ε hε
  constructor
  · obtain ⟨value, hvalue⟩ := exists_lt_iInf_add
      (fun value ↦ body.toFormula.realize M (Fin.cons value assignment)) ε hε
    refine ⟨value, ?_⟩
    have hbody :
        (body.toFormula.realize M (Fin.cons value assignment) : ℝ) =
          (body.toFormula.realize N
            (Fin.cons (f sort value) (f.mapAssignment assignment)) : ℝ) := by
      have hbody' := congrArg Subtype.val
        (hpreserves body (Fin.cons value assignment))
      exact hbody'.trans (congrArg
        (fun mapped : N.Assignment (Context.cons sort Γ) ↦
          (body.toFormula.realize N mapped : ℝ))
        (f.mapAssignment_cons value assignment))
    have hquantifier :
        ((Formula.iInf sort body.toFormula).realize M assignment : ℝ) =
          ((Formula.iInf sort body.toFormula).realize N
            (f.mapAssignment assignment) : ℝ) := by
      simpa only [RationalFormula.toFormula] using congrArg Subtype.val
        (hpreserves (.iInf sort body) assignment)
    change (body.toFormula.realize M (Fin.cons value assignment) : ℝ) <
      ((Formula.iInf sort body.toFormula).realize M assignment : ℝ) + ε at hvalue
    rw [← hbody, ← hquantifier]
    exact hvalue
  · obtain ⟨value, hvalue⟩ := exists_iSup_lt_add
      (fun value ↦ body.toFormula.realize M (Fin.cons value assignment)) ε hε
    refine ⟨value, ?_⟩
    have hbody :
        (body.toFormula.realize M (Fin.cons value assignment) : ℝ) =
          (body.toFormula.realize N
            (Fin.cons (f sort value) (f.mapAssignment assignment)) : ℝ) := by
      have hbody' := congrArg Subtype.val
        (hpreserves body (Fin.cons value assignment))
      exact hbody'.trans (congrArg
        (fun mapped : N.Assignment (Context.cons sort Γ) ↦
          (body.toFormula.realize N mapped : ℝ))
        (f.mapAssignment_cons value assignment))
    have hquantifier :
        ((Formula.iSup sort body.toFormula).realize M assignment : ℝ) =
          ((Formula.iSup sort body.toFormula).realize N
            (f.mapAssignment assignment) : ℝ) := by
      simpa only [RationalFormula.toFormula] using congrArg Subtype.val
        (hpreserves (.iSup sort body) assignment)
    change ((Formula.iSup sort body.toFormula).realize M assignment : ℝ) <
      (body.toFormula.realize M (Fin.cons value assignment) : ℝ) + ε at hvalue
    rw [← hbody, ← hquantifier]
    exact hvalue

/-- Rational formula density upgrades rational approximate witnesses to
approximate witnesses for every semantic formula. -/
theorem hasApproximateQuantifierWitnesses_of_rational
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (hrational : f.HasApproximateRationalQuantifierWitnesses) :
    f.HasApproximateQuantifierWitnesses := by
  intro arity Γ sort body assignment ε hε
  have hquarter : 0 < ε / 4 := by linarith
  obtain ⟨rational, hclose⟩ :=
    body.exists_rationalFormula_uniformly_close hquarter
  obtain ⟨hinfWitness, hsupWitness⟩ :=
    hrational rational assignment (ε / 4) hquarter
  constructor
  · obtain ⟨value, hvalue⟩ := hinfWitness
    refine ⟨value, ?_⟩
    simp only [Formula.realize] at hvalue ⊢
    have himage := hclose N
      (Fin.cons (f sort value) (f.mapAssignment assignment))
    have hinf := abs_coe_iInf_sub_coe_iInf_le
      (fun other : N.Carrier sort ↦ rational.toFormula.realize N
        (Fin.cons other (f.mapAssignment assignment)))
      (fun other : N.Carrier sort ↦ body.realize N
        (Fin.cons other (f.mapAssignment assignment)))
      (fun other ↦ (hclose N
        (Fin.cons other (f.mapAssignment assignment))).le)
    change |(↑(⨅ other : N.Carrier sort,
        rational.toFormula.realize N
          (Fin.cons other (f.mapAssignment assignment))) : ℝ) -
      (↑(⨅ other : N.Carrier sort, body.realize N
          (Fin.cons other (f.mapAssignment assignment))) : ℝ)| ≤ ε / 4 at hinf
    rw [abs_lt] at himage
    rw [abs_le] at hinf
    rcases himage with ⟨himageLower, himageUpper⟩
    rcases hinf with ⟨hinfLower, hinfUpper⟩
    let rationalImage : ℝ := rational.toFormula.realize N
      (Fin.cons (f sort value) (f.mapAssignment assignment))
    let bodyImage : ℝ := body.realize N
      (Fin.cons (f sort value) (f.mapAssignment assignment))
    let rationalInf : ℝ := ↑(⨅ other : N.Carrier sort,
      rational.toFormula.realize N
        (Fin.cons other (f.mapAssignment assignment)))
    let bodyInf : ℝ := ↑(⨅ other : N.Carrier sort,
      body.realize N (Fin.cons other (f.mapAssignment assignment)))
    change rationalImage < rationalInf + ε / 4 at hvalue
    change -(ε / 4) < rationalImage - bodyImage at himageLower
    change rationalInf - bodyInf ≤ ε / 4 at hinfUpper
    change bodyImage < bodyInf + ε
    linarith
  · obtain ⟨value, hvalue⟩ := hsupWitness
    refine ⟨value, ?_⟩
    simp only [Formula.realize] at hvalue ⊢
    have himage := hclose N
      (Fin.cons (f sort value) (f.mapAssignment assignment))
    have hsup := abs_coe_iSup_sub_coe_iSup_le
      (fun other : N.Carrier sort ↦ rational.toFormula.realize N
        (Fin.cons other (f.mapAssignment assignment)))
      (fun other : N.Carrier sort ↦ body.realize N
        (Fin.cons other (f.mapAssignment assignment)))
      (fun other ↦ (hclose N
        (Fin.cons other (f.mapAssignment assignment))).le)
    change |(↑(⨆ other : N.Carrier sort,
        rational.toFormula.realize N
          (Fin.cons other (f.mapAssignment assignment))) : ℝ) -
      (↑(⨆ other : N.Carrier sort, body.realize N
          (Fin.cons other (f.mapAssignment assignment))) : ℝ)| ≤ ε / 4 at hsup
    rw [abs_lt] at himage
    rw [abs_le] at hsup
    rcases himage with ⟨himageLower, himageUpper⟩
    rcases hsup with ⟨hsupLower, hsupUpper⟩
    let rationalImage : ℝ := rational.toFormula.realize N
      (Fin.cons (f sort value) (f.mapAssignment assignment))
    let bodyImage : ℝ := body.realize N
      (Fin.cons (f sort value) (f.mapAssignment assignment))
    let rationalSup : ℝ := ↑(⨆ other : N.Carrier sort,
      rational.toFormula.realize N
        (Fin.cons other (f.mapAssignment assignment)))
    let bodySup : ℝ := ↑(⨆ other : N.Carrier sort,
      body.realize N (Fin.cons other (f.mapAssignment assignment)))
    change rationalSup < rationalImage + ε / 4 at hvalue
    change rationalImage - bodyImage < ε / 4 at himageUpper
    change -(ε / 4) ≤ rationalSup - bodySup at hsupLower
    change bodySup < bodyImage + ε
    linarith

/-- Approximate quantifier witnesses imply preservation of every formula. -/
theorem isElementary_of_approximateQuantifierWitnesses
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (happrox : f.HasApproximateQuantifierWitnesses) : f.IsElementary := by
  intro arity Γ formula assignment
  induction formula with
  | distance left right =>
      exact Formula.realize_embedding_of_quantifierFree f
        (.distance left right) assignment
  | predicate symbol arguments =>
      exact Formula.realize_embedding_of_quantifierFree f
        (.predicate symbol arguments) assignment
  | constant value => rfl
  | connective gate children induction =>
      simp only [Formula.realize]
      apply congrArg gate
      funext i
      exact induction i assignment
  | iSup sort body induction =>
      simp only [Formula.realize]
      refine iSup_eq_of_approximate_image (f sort)
        (fun value ↦ body.realize M (Fin.cons value assignment))
        (fun value ↦ body.realize N
          (Fin.cons value (f.mapAssignment assignment))) ?_ ?_
      · intro value
        simpa only [mapAssignment_cons] using
          induction (Fin.cons value assignment)
      · intro ε hε
        exact (happrox body assignment ε hε).2
  | iInf sort body induction =>
      simp only [Formula.realize]
      refine iInf_eq_of_approximate_image (f sort)
        (fun value ↦ body.realize M (Fin.cons value assignment))
        (fun value ↦ body.realize N
          (Fin.cons value (f.mapAssignment assignment))) ?_ ?_
      · intro value
        simpa only [mapAssignment_cons] using
          induction (Fin.cons value assignment)
      · intro ε hε
        exact (happrox body assignment ε hε).1

/-- A structure embedding with dense range in every sort is elementary.  The
proof uses continuity of the quantified body to move an arbitrary ambient
near-witness into the dense image, then applies Tarski--Vaught. -/
theorem isElementary_of_denseRange
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (hdense : ∀ sort, DenseRange (f sort)) : f.IsElementary := by
  apply f.isElementary_of_approximateQuantifierWitnesses
  intro arity Γ sort body assignment ε hε
  let extend : N.Carrier sort → N.Assignment (Context.cons sort Γ) :=
    fun value ↦ Fin.cons value (f.mapAssignment assignment)
  have hextend : Continuous extend := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · exact continuous_id
    · exact continuous_const
  let value : N.Carrier sort → ℝ :=
    fun point ↦ body.realize N (extend point)
  have hvalue : Continuous value :=
    continuous_subtype_val.comp
      ((body.realize_uniformContinuous N).continuous.comp hextend)
  constructor
  · obtain ⟨ambient, hambient⟩ := exists_lt_iInf_add
      (fun point : N.Carrier sort ↦ body.realize N (extend point)) ε hε
    let good : Set (N.Carrier sort) :=
      {point | value point <
        ((Formula.iInf sort body).realize N
          (f.mapAssignment assignment) : ℝ) + ε}
    have hgoodOpen : IsOpen good :=
      isOpen_lt hvalue continuous_const
    obtain ⟨domain, hdomain⟩ :=
      (hdense sort).exists_mem_open hgoodOpen ⟨ambient, hambient⟩
    exact ⟨domain, hdomain⟩
  · obtain ⟨ambient, hambient⟩ := exists_iSup_lt_add
      (fun point : N.Carrier sort ↦ body.realize N (extend point)) ε hε
    let good : Set (N.Carrier sort) :=
      {point |
        ((Formula.iSup sort body).realize N
          (f.mapAssignment assignment) : ℝ) < value point + ε}
    have hgoodOpen : IsOpen good :=
      isOpen_lt continuous_const (hvalue.add continuous_const)
    obtain ⟨domain, hdomain⟩ :=
      (hdense sort).exists_mem_open hgoodOpen ⟨ambient, hambient⟩
    exact ⟨domain, hdomain⟩

/-- Preservation of the rational fragment already implies elementarity.  The
proof first extracts rational approximate witnesses and then uses uniform
rational formula density. -/
theorem isElementary_of_preservesRationalFormulas
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (hpreserves : f.PreservesRationalFormulas) : f.IsElementary := by
  apply f.isElementary_of_approximateQuantifierWitnesses
  apply f.hasApproximateQuantifierWitnesses_of_rational
  exact f.hasApproximateRationalQuantifierWitnesses_of_preservesRationalFormulas
    hpreserves

/-- Equality of all rational formulas on a dense family of assignments is a
dense-completion Tarski--Vaught criterion for elementarity. -/
theorem isElementary_of_rationalFormula_eq_on_denseAssignments
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    (dense : DenseAssignmentPresentation.{u, v, w, x, z} M)
    (heq : f.PreservesRationalFormulasOnDenseAssignments dense) :
    f.IsElementary :=
  f.isElementary_of_preservesRationalFormulas
    (f.preservesRationalFormulas_of_denseAssignments dense heq)

end Embedding

namespace ElementaryEmbedding

/-- Elementary embeddings supply approximate witnesses from their domains for
both primitive quantifiers. -/
theorem hasApproximateQuantifierWitnesses {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : ElementaryEmbedding M N) :
    f.toEmbedding.HasApproximateQuantifierWitnesses := by
  intro arity Γ sort body assignment ε hε
  constructor
  · obtain ⟨value, hvalue⟩ := exists_lt_iInf_add
      (fun value ↦ body.realize M (Fin.cons value assignment)) ε hε
    refine ⟨value, ?_⟩
    have hassignment :
        f.toEmbedding.mapAssignment (Fin.cons value assignment) =
          (Fin.cons (f sort value) (f.toEmbedding.mapAssignment assignment) :
            N.Assignment (Context.cons sort Γ)) :=
      f.toEmbedding.mapAssignment_cons value assignment
    have hbody : (body.realize M (Fin.cons value assignment) : ℝ) =
        (body.realize N
          (Fin.cons (f sort value)
            (f.toEmbedding.mapAssignment assignment)) : ℝ) := by
      rw [← hassignment]
      exact congrArg Subtype.val
        (f.map_formula body (Fin.cons value assignment))
    have hquantifier := congrArg Subtype.val
      (f.map_formula (Formula.iInf sort body) assignment)
    change (body.realize M (Fin.cons value assignment) : ℝ) <
      ((Formula.iInf sort body).realize M assignment : ℝ) + ε at hvalue
    rw [← hbody, ← hquantifier]
    exact hvalue
  · obtain ⟨value, hvalue⟩ := exists_iSup_lt_add
      (fun value ↦ body.realize M (Fin.cons value assignment)) ε hε
    refine ⟨value, ?_⟩
    have hassignment :
        f.toEmbedding.mapAssignment (Fin.cons value assignment) =
          (Fin.cons (f sort value) (f.toEmbedding.mapAssignment assignment) :
            N.Assignment (Context.cons sort Γ)) :=
      f.toEmbedding.mapAssignment_cons value assignment
    have hbody : (body.realize M (Fin.cons value assignment) : ℝ) =
        (body.realize N
          (Fin.cons (f sort value)
            (f.toEmbedding.mapAssignment assignment)) : ℝ) := by
      rw [← hassignment]
      exact congrArg Subtype.val
        (f.map_formula body (Fin.cons value assignment))
    have hquantifier := congrArg Subtype.val
      (f.map_formula (Formula.iSup sort body) assignment)
    change ((Formula.iSup sort body).realize M assignment : ℝ) <
      (body.realize M (Fin.cons value assignment) : ℝ) + ε at hvalue
    rw [← hbody, ← hquantifier]
    exact hvalue

end ElementaryEmbedding

namespace Embedding

/-- The approximate Tarski--Vaught criterion. -/
theorem isElementary_iff_hasApproximateQuantifierWitnesses
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N) :
    f.IsElementary ↔ f.HasApproximateQuantifierWitnesses := by
  constructor
  · intro hf
    let elementary : ElementaryEmbedding M N :=
      { toEmbedding := f
        map_formula := hf }
    intro arity Γ sort body assignment ε hε
    simpa [elementary, Formula.realize] using
      elementary.hasApproximateQuantifierWitnesses body assignment ε hε
  · exact f.isElementary_of_approximateQuantifierWitnesses

end Embedding

namespace Substructure

/-- Tarski--Vaught specialized to the canonical inclusion of a substructure. -/
theorem isElementary_iff_hasApproximateQuantifierWitnesses
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L} (A : Substructure M) :
    A.IsElementary ↔ A.inclusion.HasApproximateQuantifierWitnesses :=
  A.inclusion.isElementary_iff_hasApproximateQuantifierWitnesses

/-- A substructure whose canonical inclusion has dense range in every sort is
elementary. -/
theorem isElementary_of_denseRange
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L} (A : Substructure M)
    (hdense : ∀ sort, DenseRange (A.inclusion sort)) : A.IsElementary :=
  A.inclusion.isElementary_of_denseRange hdense

/-- Dense rational-formula preservation specialized to a substructure's
canonical inclusion. -/
theorem isElementary_of_rationalFormula_eq_on_denseAssignments
    {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L} (A : Substructure M)
    (dense : DenseAssignmentPresentation.{u, v, w, x, z} A.toPrestructure)
    (heq : A.inclusion.PreservesRationalFormulasOnDenseAssignments dense) :
    A.IsElementary :=
  A.inclusion.isElementary_of_rationalFormula_eq_on_denseAssignments dense heq

end Substructure

end ContinuousLogic
