import ContinuousLogic.Types.Definable
import ContinuousLogic.Types.Metric
import ContinuousLogic.Types.MetricTopology
import ContinuousLogic.FormulaContinuity

/-!
# Dense parameter restriction

Formula continuity permits every finite family of named parameter occurrences
to be moved into a sortwise dense subfamily with a uniform semantic error.
The estimate extends from realized tuples to all complete types by the defining
closure, making parameter restriction injective.  Combined with the existing
surjectivity, topology, and intrinsic-metric realization theorems, this proves
all of BBHU Proposition 8.11(4).
-/

namespace ContinuousLogic

noncomputable section

open scoped Topology

universe u v w x z q

/-- The image of a family of small parameter names is dense in the named
large parameters, sort by sort, in their ambient structure. -/
def ParameterImageDense {L : Signature.{u, v, w}}
    {SmallParameters : L.SortType → Type q}
    {Parameters : L.SortType → Type z}
    (map : ∀ sort, SmallParameters sort → Parameters sort)
    (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) : Prop :=
  ∀ sort name ε, 0 < ε → ∃ smallName,
    dist (parameter sort (map sort smallName)) (parameter sort name) < ε

namespace TupleVariableSource

variable {L : Signature.{u, v, w}}
  {SmallParameters : L.SortType → Type q}
  {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity} {sort : L.SortType}
  {M : Prestructure.{u, v, w, x} L}
  {map : ∀ sort, SmallParameters sort → Parameters sort}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Replace a large named parameter by a nearby name in a dense small family;
object-variable sources are unchanged. -/
noncomputable def approximateDenseParameter
    (source : TupleVariableSource domain Parameters sort)
    (hDense : ParameterImageDense map M parameter)
    (δ : ℝ) (hδ : 0 < δ) :
    TupleVariableSource domain SmallParameters sort :=
  match source with
  | .variable var => .variable var
  | .parameter name => .parameter (Classical.choose (hDense sort name δ hδ))

theorem dist_value_approximateDenseParameter_lt
    (source : TupleVariableSource domain Parameters sort)
    (hDense : ParameterImageDense map M parameter)
    (δ : ℝ) (hδ : 0 < δ) (tuple : M.Assignment domain) :
    dist
        ((source.approximateDenseParameter hDense δ hδ).value M
          (fun nameSort name ↦ parameter nameSort (map nameSort name)) tuple)
        (source.value M parameter tuple) < δ := by
  cases source with
  | «variable» var =>
      change dist (Context.Variable.lookup tuple var)
          (Context.Variable.lookup tuple var) < δ
      simpa using hδ
  | parameter name =>
      exact Classical.choose_spec (hDense sort name δ hδ)

end TupleVariableSource

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}}
  {SmallParameters : L.SortType → Type q}
  {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {map : ∀ sort, SmallParameters sort → Parameters sort}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- Approximate a parameterized formula by replacing each of its finitely
many named-parameter occurrences with a nearby small name. -/
noncomputable def approximateDenseParameters
    (formula : ParameterizedFormula L Parameters domain)
    (hDense : ParameterImageDense map M parameter)
    (δ : ℝ) (hδ : 0 < δ) :
    ParameterizedFormula L SmallParameters domain where
  formulaArity := formula.formulaArity
  formulaDomain := formula.formulaDomain
  source := fun i ↦
    (formula.source i).approximateDenseParameter hDense δ hδ
  formula := formula.formula

/-- Every formula over a dense large parameter family is uniformly
approximated, on the ambient structure, by a formula over the small family. -/
theorem exists_denseParameterApproximation
    (hDense : ParameterImageDense map M parameter)
    (formula : ParameterizedFormula L Parameters domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ approximation : ParameterizedFormula L SmallParameters domain,
      ∀ tuple,
        dist (approximation.value M
            (fun sort name ↦ parameter sort (map sort name)) tuple)
          (formula.value M parameter tuple) < ε := by
  obtain ⟨δ, hδ, hformula⟩ := Metric.uniformContinuous_iff.mp
    (formula.formula.realize_uniformContinuous M) ε hε
  let approximation := formula.approximateDenseParameters hDense δ hδ
  refine ⟨approximation, fun tuple ↦ ?_⟩
  apply hformula
  apply (dist_pi_lt_iff hδ).2
  intro i
  exact (formula.source i).dist_value_approximateDenseParameter_lt
    hDense δ hδ tuple

end ParameterizedFormula

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}}
  {SmallParameters : L.SortType → Type q}
  {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}
  {M : Prestructure.{u, v, w, x} L}
  {map : ∀ sort, SmallParameters sort → Parameters sort}
  {parameter : ∀ sort, Parameters sort → M.Carrier sort}

/-- A uniform bound between two formula evaluations on realized tuples
extends to every complete type by the defining closure. -/
theorem evaluation_dist_le_of_realized
    (first second : ParameterizedFormula L Parameters domain)
    {ε : ℝ} (h : ∀ tuple,
      dist (first.value M parameter tuple) (second.value M parameter tuple) ≤ ε)
    (type : CompleteTypeSpace M parameter domain) :
    dist (type.1 first) (type.1 second) ≤ ε := by
  let bounded : Set (CompleteTypeProfile L Parameters domain) :=
    { profile | dist (profile first) (profile second) ≤ ε }
  have hclosed : IsClosed bounded := by
    exact isClosed_le
      ((continuous_apply first).dist (continuous_apply second)) continuous_const
  have hsubset : Set.range (realizedCompleteTypeProfile M parameter) ⊆ bounded := by
    rintro _ ⟨tuple, rfl⟩
    exact h tuple
  exact (closure_minimal hsubset hclosed) type.2

/-- Dense-parameter approximation remains uniform on the compact space of
complete types, not merely on the dense family of realized types. -/
theorem exists_denseParameterFormula_uniformly_close
    (hDense : ParameterImageDense map M parameter)
    (formula : ParameterizedFormula L Parameters domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ approximation : ParameterizedFormula L SmallParameters domain,
      ∀ type : CompleteTypeSpace M parameter domain,
        dist (type.1 (approximation.reindexParameters map))
          (type.1 formula) < ε := by
  obtain ⟨approximation, happroximation⟩ :=
    formula.exists_denseParameterApproximation hDense (half_pos hε)
  refine ⟨approximation, fun type ↦ ?_⟩
  have hbound : dist (type.1 (approximation.reindexParameters map))
      (type.1 formula) ≤ ε / 2 := by
    apply evaluation_dist_le_of_realized
    intro tuple
    simpa only [ParameterizedFormula.value_reindexParameters] using
      (happroximation tuple).le
  exact hbound.trans_lt (half_lt_self hε)

/-- If the small named parameter family is dense in the large one, restriction
of complete types is injective.  This is the substantive part of BBHU
Proposition 8.11(4). -/
theorem parameterRestriction_injective_of_dense
    (hDense : ParameterImageDense map M parameter) :
    Function.Injective
      (parameterRestriction (domain := domain) map M parameter) := by
  intro first second hrestriction
  apply Subtype.ext
  funext formula
  by_contra hne
  let d := dist (first.1 formula) (second.1 formula)
  have hd : 0 < d := dist_pos.mpr hne
  have hthird : 0 < d / 3 := div_pos hd (by norm_num)
  obtain ⟨approximation, happroximation⟩ :=
    exists_denseParameterFormula_uniformly_close hDense formula hthird
  let lifted := approximation.reindexParameters map
  have hmiddle : first.1 lifted = second.1 lifted := by
    have hcoordinate := congrArg (fun type ↦ type.1 approximation) hrestriction
    exact hcoordinate
  have hfirst : dist (first.1 formula) (first.1 lifted) < d / 3 := by
    simpa only [lifted, dist_comm] using happroximation first
  have hsecond : dist (second.1 lifted) (second.1 formula) < d / 3 := by
    simpa only [lifted] using happroximation second
  have htriangle : d ≤
      dist (first.1 formula) (first.1 lifted) +
        dist (second.1 lifted) (second.1 formula) := by
    dsimp only [d]
    calc
      dist (first.1 formula) (second.1 formula) ≤
          dist (first.1 formula) (first.1 lifted) +
            dist (first.1 lifted) (second.1 formula) :=
        dist_triangle _ _ _
      _ = dist (first.1 formula) (first.1 lifted) +
            dist (second.1 lifted) (second.1 formula) := by rw [hmiddle]
  linarith

/-- Under dense parameters, restriction is a homeomorphism for the logic
topologies. -/
theorem parameterRestriction_isHomeomorph_of_dense
    (hDense : ParameterImageDense map M parameter) :
    IsHomeomorph (parameterRestriction (domain := domain) map M parameter) := by
  rw [isHomeomorph_iff_continuous_bijective]
  exact ⟨continuous_parameterRestriction map M parameter,
    parameterRestriction_injective_of_dense hDense,
    parameterRestriction_surjective map M parameter⟩

/-- The bundled logic-topology homeomorphism induced by dense parameter
restriction. -/
noncomputable def parameterRestrictionHomeomorphOfDense
    (hDense : ParameterImageDense map M parameter) :
    CompleteTypeSpace M parameter domain ≃ₜ
      CompleteTypeSpace M
        (fun sort name ↦ parameter sort (map sort name)) domain :=
  (parameterRestriction_isHomeomorph_of_dense hDense).homeomorph
    (parameterRestriction (domain := domain) map M parameter)

@[simp]
theorem parameterRestrictionHomeomorphOfDense_apply
    (hDense : ParameterImageDense map M parameter)
    (type : CompleteTypeSpace M parameter domain) :
    parameterRestrictionHomeomorphOfDense hDense type =
      parameterRestriction (domain := domain) map M parameter type :=
  rfl

/-- Under dense parameters, restriction preserves the intrinsic type metric
exactly.  Together with surjectivity this is the isometric part of BBHU
Proposition 8.11(4). -/
theorem intrinsicNNDist_parameterRestriction_eq_of_dense
    (hDense : ParameterImageDense map M parameter)
    (first second : CompleteTypeSpace M parameter domain) :
    intrinsicNNDist
        (parameterRestriction (domain := domain) map M parameter first)
        (parameterRestriction (domain := domain) map M parameter second) =
      intrinsicNNDist first second := by
  apply le_antisymm
  · exact intrinsicNNDist_parameterRestriction_le map first second
  · let smallFirst := parameterRestriction (domain := domain) map M parameter first
    let smallSecond := parameterRestriction (domain := domain) map M parameter second
    obtain ⟨joint, _, hleft, hright, hdistance⟩ :=
      exists_minimizing_commonRealization smallFirst smallSecond
    let N := ReducedProduct.completedReducedProduct
      (realizingUltrafilter joint.1) (fun _ ↦ M)
    let embedding : ElementaryEmbedding M N.toPrestructure :=
      ultrapowerElementaryEmbedding joint.1
    let left : N.toPrestructure.Assignment domain :=
      JointExtension.ultrapowerLeft smallFirst smallSecond joint
    let right : N.toPrestructure.Assignment domain :=
      JointExtension.ultrapowerRight smallFirst smallSecond joint
    have hinjective := parameterRestriction_injective_of_dense
      (domain := domain) hDense
    have hleftLarge : typeOfElementaryExtension (parameter := parameter)
        embedding left = first := by
      apply hinjective
      rw [parameterRestriction_typeOfElementaryExtension]
      exact hleft
    have hrightLarge : typeOfElementaryExtension (parameter := parameter)
        embedding right = second := by
      apply hinjective
      rw [parameterRestriction_typeOfElementaryExtension]
      exact hright
    calc
      intrinsicNNDist first second ≤ tupleNNDist N.Carrier left right :=
        intrinsicNNDist_le_tupleNNDist_of_commonRealization
          first second embedding left right hleftLarge hrightLarge
      _ = intrinsicNNDist smallFirst smallSecond := hdistance

/-- Dense parameter restriction between the intrinsic-metric presentations.
-/
def intrinsicParameterRestriction
    (type : IntrinsicTypeSpace (M := M) (parameter := parameter)
      (domain := domain)) :
    IntrinsicTypeSpace (M := M)
      (parameter := fun sort name ↦ parameter sort (map sort name))
      (domain := domain) :=
  ⟨parameterRestriction (domain := domain) map M parameter
    type.toCompleteTypeSpace⟩

/-- Dense parameter restriction is an isometry for the intrinsic metric. -/
theorem intrinsicParameterRestriction_isometry_of_dense
    (hDense : ParameterImageDense map M parameter) :
    Isometry (intrinsicParameterRestriction (domain := domain)
      (map := map) (M := M) (parameter := parameter)) := by
  apply Isometry.of_dist_eq
  intro first second
  change (intrinsicNNDist
      (parameterRestriction (domain := domain) map M parameter
        first.toCompleteTypeSpace)
      (parameterRestriction (domain := domain) map M parameter
        second.toCompleteTypeSpace) : ℝ) =
    (intrinsicNNDist first.toCompleteTypeSpace second.toCompleteTypeSpace : ℝ)
  exact_mod_cast intrinsicNNDist_parameterRestriction_eq_of_dense
    hDense first.toCompleteTypeSpace second.toCompleteTypeSpace

/-- Dense parameter restriction is surjective on the intrinsic-metric
presentations. -/
theorem intrinsicParameterRestriction_surjective
    (map : ∀ sort, SmallParameters sort → Parameters sort) :
    Function.Surjective
      (intrinsicParameterRestriction (domain := domain)
        (map := map) (M := M) (parameter := parameter)) := by
  intro target
  obtain ⟨source, hsource⟩ := parameterRestriction_surjective
    (domain := domain) map M parameter target.toCompleteTypeSpace
  refine ⟨⟨source⟩, ?_⟩
  apply IntrinsicTypeSpace.ext
  exact hsource

end CompleteTypeSpace

end

end ContinuousLogic
