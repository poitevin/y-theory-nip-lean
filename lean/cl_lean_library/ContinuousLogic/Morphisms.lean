import ContinuousLogic.FormulaContinuity
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Structure embeddings

An embedding between prestructures is a sortwise isometry that commutes with
every function interpretation and preserves every predicate interpretation
exactly.  The isometry field records preservation of the distinguished metric,
which is semantic rather than an arbitrary predicate symbol in the generic
syntax.

Embeddings preserve terms and quantifier-free formulas.  Preservation of all
formulas is packaged separately as `ElementaryEmbedding`; this distinction is
the boundary used by Tarski--Vaught.
-/

namespace ContinuousLogic

universe u v w x y z

/-- A structure-preserving, sortwise isometric map of prestructures. -/
structure Embedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L) where
  toFun : ∀ sort, M.Carrier sort → N.Carrier sort
  isometry : ∀ sort, Isometry (toFun sort)
  map_function : ∀ {arity domain codomain}
      (symbol : L.Function (arity := arity) domain codomain)
      (arguments : M.Assignment domain),
    toFun codomain (M.functionInterpretation symbol arguments) =
      N.functionInterpretation symbol
        (fun i ↦ toFun (domain i) (arguments i))
  map_predicate : ∀ {arity domain}
      (symbol : L.Predicate (arity := arity) domain)
      (arguments : M.Assignment domain),
    M.predicateInterpretation symbol arguments =
      N.predicateInterpretation symbol
        (fun i ↦ toFun (domain i) (arguments i))

namespace Embedding

instance {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} :
    CoeFun (Embedding M N)
      (fun _ ↦ ∀ sort, M.Carrier sort → N.Carrier sort) :=
  ⟨Embedding.toFun⟩

/-- Map a typed assignment coordinatewise along an embedding. -/
def mapAssignment {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    {arity : ℕ} {Γ : Context L arity} (assignment : M.Assignment Γ) :
    N.Assignment Γ :=
  fun i ↦ f (Γ i) (assignment i)

/-- Mapping assignments along an embedding is continuous. -/
theorem mapAssignment_continuous {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    {arity : ℕ} {Γ : Context L arity} :
    Continuous (f.mapAssignment : M.Assignment Γ → N.Assignment Γ) := by
  apply continuous_pi
  intro i
  exact (f.isometry (Γ i)).continuous.comp (continuous_apply i)

/-- The identity embedding. -/
def id {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Embedding M M where
  toFun := fun _ x ↦ x
  isometry := fun _ ↦ isometry_id
  map_function := fun _ _ ↦ rfl
  map_predicate := fun _ _ ↦ rfl

/-- Composition of structure embeddings. -/
def comp {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {P : Prestructure.{u, v, w, z} L}
    (g : Embedding N P) (f : Embedding M N) : Embedding M P where
  toFun := fun sort ↦ g sort ∘ f sort
  isometry := fun sort ↦ (g.isometry sort).comp (f.isometry sort)
  map_function := by
    intro arity domain codomain symbol arguments
    rw [Function.comp_apply, f.map_function, g.map_function]
    rfl
  map_predicate := by
    intro arity domain symbol arguments
    rw [f.map_predicate, g.map_predicate]
    rfl

@[simp]
theorem mapAssignment_id {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ}
    {Γ : Context L arity} (assignment : M.Assignment Γ) :
    (id M).mapAssignment assignment = assignment :=
  rfl

@[simp]
theorem mapAssignment_comp {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {P : Prestructure.{u, v, w, z} L}
    (g : Embedding N P) (f : Embedding M N) {arity : ℕ}
    {Γ : Context L arity} (assignment : M.Assignment Γ) :
    (g.comp f).mapAssignment assignment =
      g.mapAssignment (f.mapAssignment assignment) :=
  rfl

@[simp]
theorem mapAssignment_cons {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    {arity : ℕ} {Γ : Context L arity} {sort : L.SortType}
    (value : M.Carrier sort) (assignment : M.Assignment Γ) :
    f.mapAssignment (Fin.cons value assignment) =
      (Fin.cons (f sort value) (f.mapAssignment assignment) :
        N.Assignment (Context.cons sort Γ)) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-- Embeddings commute exactly with evaluation of every term. -/
@[simp]
theorem realize_term {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N)
    {arity : ℕ} {Γ : Context L arity} {sort}
    (term : Term L Γ sort) (assignment : M.Assignment Γ) :
    f sort (term.realize M assignment) =
      term.realize N (f.mapAssignment assignment) := by
  induction term with
  | «variable» var =>
      cases var
      rfl
  | func symbol arguments induction =>
      rw [Term.realize, f.map_function]
      apply congrArg (N.functionInterpretation symbol)
      funext i
      exact induction i

/-- An embedding between separated structures is injective on each sort. -/
theorem injective {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (f : Embedding M.toPrestructure N.toPrestructure) (sort : L.SortType) :
    Function.Injective (f sort) := by
  intro a b hab
  apply M.eq_of_nndist_eq_zero
  rw [← (f.isometry sort).nndist_eq, hab, nndist_self]

end Embedding

/-- An isomorphism is a bijective structure embedding.  Bijectivity is kept
explicit even for prestructures, whose sortwise pseudometrics need not be
separated. -/
structure Isomorphism {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L) extends Embedding M N where
  bijective : ∀ sort, Function.Bijective (toEmbedding sort)

namespace Isomorphism

instance {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} :
    Coe (Isomorphism M N) (Embedding M N) :=
  ⟨Isomorphism.toEmbedding⟩

instance {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} :
    CoeFun (Isomorphism M N)
      (fun _ ↦ ∀ sort, M.Carrier sort → N.Carrier sort) :=
  ⟨fun f ↦ f.toEmbedding.toFun⟩

/-- The identity isomorphism. -/
def id {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Isomorphism M M where
  toEmbedding := Embedding.id M
  bijective := fun _ ↦ Function.bijective_id

/-- Composition of structure isomorphisms. -/
def comp {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {P : Prestructure.{u, v, w, z} L}
    (g : Isomorphism N P) (f : Isomorphism M N) : Isomorphism M P where
  toEmbedding := g.toEmbedding.comp f.toEmbedding
  bijective := fun sort ↦ (g.bijective sort).comp (f.bijective sort)

/-- The sortwise equivalence underlying an isomorphism. -/
noncomputable def toEquiv {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Isomorphism M N)
    (sort : L.SortType) : M.Carrier sort ≃ N.Carrier sort :=
  Equiv.ofBijective (f sort) (f.bijective sort)

@[simp]
theorem toEquiv_apply {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Isomorphism M N)
    (sort : L.SortType) (value : M.Carrier sort) :
    f.toEquiv sort value = f sort value :=
  rfl

/-- The inverse structure isomorphism. -/
noncomputable def symm {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Isomorphism M N) :
    Isomorphism N M where
  toEmbedding :=
    { toFun := fun sort ↦ (f.toEquiv sort).symm
      isometry := by
        intro sort left right
        rw [← f.isometry sort
          ((f.toEquiv sort).symm left) ((f.toEquiv sort).symm right)]
        change edist ((f.toEquiv sort) ((f.toEquiv sort).symm left))
          ((f.toEquiv sort) ((f.toEquiv sort).symm right)) = edist left right
        simp
      map_function := by
        intro arity domain codomain symbol arguments
        apply (f.toEquiv codomain).injective
        rw [Equiv.apply_symm_apply]
        symm
        change f codomain (M.functionInterpretation symbol
          (fun i ↦ (f.toEquiv (domain i)).symm (arguments i))) = _
        rw [f.map_function]
        congr 1
        funext i
        exact (f.toEquiv (domain i)).apply_symm_apply (arguments i)
      map_predicate := by
        intro arity domain symbol arguments
        symm
        rw [f.map_predicate symbol
          (fun i ↦ (f.toEquiv (domain i)).symm (arguments i))]
        congr 1
        funext i
        exact (f.toEquiv (domain i)).apply_symm_apply (arguments i) }
  bijective := fun sort ↦ (f.toEquiv sort).symm.bijective

end Isomorphism

namespace Formula

/-- Syntactic quantifier-freeness for generic many-sorted formulas. -/
inductive IsQuantifierFree {L : Signature.{u, v, w}} :
    {arity : ℕ} → {Γ : Context L arity} → Formula L Γ → Prop
  | distance {arity : ℕ} {Γ : Context L arity} {sort}
      (left right : Term L Γ sort) : IsQuantifierFree (.distance left right)
  | predicate {arity : ℕ} {Γ : Context L arity}
      {symbolArity : ℕ} {domain}
      (symbol : L.Predicate (arity := symbolArity) domain)
      (arguments : ∀ i, Term L Γ (domain i)) :
      IsQuantifierFree (.predicate symbol arguments)
  | constant {arity : ℕ} {Γ : Context L arity} (value : TruthValue) :
      IsQuantifierFree (.constant value)
  | connective {arity : ℕ} {Γ : Context L arity}
      {connectiveArity : ℕ} (gate : Connective connectiveArity)
      (children : Fin connectiveArity → Formula L Γ)
      (hchildren : ∀ i, IsQuantifierFree (children i)) :
      IsQuantifierFree (.connective gate children)

/-- Embeddings preserve every quantifier-free formula exactly. -/
theorem realize_embedding_of_quantifierFree {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (f : Embedding M N) {arity : ℕ} {Γ : Context L arity}
    {formula : Formula L Γ} (hformula : IsQuantifierFree formula)
    (assignment : M.Assignment Γ) :
    formula.realize M assignment =
      formula.realize N (f.mapAssignment assignment) := by
  induction hformula with
  | distance left right =>
      apply Subtype.ext
      simp only [Formula.realize, normalizedDistance_coe]
      rw [← f.realize_term left assignment, ← f.realize_term right assignment]
      rw [(f.isometry _).nndist_eq]
  | predicate symbol arguments =>
      simp only [Formula.realize]
      rw [f.map_predicate]
      apply congrArg (N.predicateInterpretation symbol)
      funext i
      exact f.realize_term (arguments i) assignment
  | constant value => rfl
  | connective gate children hchildren induction =>
      simp only [Formula.realize]
      apply congrArg gate
      funext i
      exact induction i

/-- Isomorphisms preserve every formula, including both quantifiers. -/
theorem realize_isomorphism {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (f : Isomorphism M N) {arity : ℕ} {Γ : Context L arity}
    (formula : Formula L Γ) (assignment : M.Assignment Γ) :
    formula.realize M assignment =
      formula.realize N (f.toEmbedding.mapAssignment assignment) := by
  induction formula with
  | distance left right =>
      exact realize_embedding_of_quantifierFree f.toEmbedding
        (.distance left right) assignment
  | predicate symbol arguments =>
      exact realize_embedding_of_quantifierFree f.toEmbedding
        (.predicate symbol arguments) assignment
  | constant value => rfl
  | connective gate children induction =>
      simp only [Formula.realize]
      apply congrArg gate
      funext i
      exact induction i assignment
  | iSup sort body induction =>
      simp only [Formula.realize]
      rw [← (f.bijective sort).2.iSup_comp]
      apply iSup_congr
      intro value
      simpa only [Embedding.mapAssignment_cons] using
        induction (Fin.cons value assignment)
  | iInf sort body induction =>
      simp only [Formula.realize]
      rw [← (f.bijective sort).2.iInf_comp]
      apply iInf_congr
      intro value
      simpa only [Embedding.mapAssignment_cons] using
        induction (Fin.cons value assignment)

end Formula

/-- An embedding is elementary when it preserves every formula under every
assignment. -/
def Embedding.IsElementary {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : Embedding M N) : Prop :=
  ∀ {arity : ℕ} {Γ : Context L arity} (formula : Formula L Γ)
    (assignment : M.Assignment Γ),
    formula.realize M assignment =
      formula.realize N (f.mapAssignment assignment)

/-- An elementary embedding is a structure embedding that preserves the value
of every formula under every assignment. -/
structure ElementaryEmbedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L)
    (N : Prestructure.{u, v, w, y} L) extends Embedding M N where
  map_formula : ∀ {arity : ℕ} {Γ : Context L arity}
      (formula : Formula L Γ) (assignment : M.Assignment Γ),
    formula.realize M assignment =
      formula.realize N (toEmbedding.mapAssignment assignment)

namespace ElementaryEmbedding

/-- Elementary embeddings are equal when their underlying sortwise maps are
equal. -/
@[ext]
theorem ext {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {f g : ElementaryEmbedding M N}
    (h : ∀ sort value, f.toEmbedding.toFun sort value =
      g.toEmbedding.toFun sort value) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr
      cases f with
      | mk f fi ff fp =>
        cases g with
        | mk g gi gf gp =>
          congr
          funext sort value
          exact h sort value

/-- The underlying embedding of an elementary embedding is elementary. -/
theorem isElementary {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (f : ElementaryEmbedding M N) :
    f.toEmbedding.IsElementary :=
  f.map_formula

instance {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} :
    CoeFun (ElementaryEmbedding M N)
      (fun _ ↦ ∀ sort, M.Carrier sort → N.Carrier sort) :=
  ⟨fun f ↦ f.toEmbedding.toFun⟩

/-- The identity elementary embedding. -/
def id {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : ElementaryEmbedding M M where
  toEmbedding := Embedding.id M
  map_formula := fun _ _ ↦ rfl

/-- Composition of elementary embeddings. -/
def comp {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    {P : Prestructure.{u, v, w, z} L}
    (g : ElementaryEmbedding N P) (f : ElementaryEmbedding M N) :
    ElementaryEmbedding M P where
  toEmbedding := g.toEmbedding.comp f.toEmbedding
  map_formula := by
    intro arity Γ formula assignment
    rw [f.map_formula, g.map_formula]
    rfl

/-- Every isomorphism is elementary. -/
def ofIsomorphism {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (f : Isomorphism M N) : ElementaryEmbedding M N where
  toEmbedding := f.toEmbedding
  map_formula := Formula.realize_isomorphism f

end ElementaryEmbedding

end ContinuousLogic
