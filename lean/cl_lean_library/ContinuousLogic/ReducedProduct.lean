import ContinuousLogic.Completion
import ContinuousLogic.Ultralimit
import Mathlib.Topology.Order.Lattice

/-!
# Many-sorted metric reduced products

Representative families are equipped sortwise with the bounded ultralimit
pseudometric.  Coordinatewise symbol interpretations assemble into a raw
`Prestructure`; the generic separation/completion layer then supplies the
separated and complete metric products.
-/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped NNReal Topology

universe u v w x κ

namespace ReducedProduct

variable {L : Signature.{u, v, w}} {ι : Type κ}
  (U : Ultrafilter ι) (M : ι → Prestructure.{u, v, w, x} L)

/-- A representative at one sort is a family of points in the corresponding
sorts of the factors. -/
def Representative (_U : Ultrafilter ι)
    (M : ι → Prestructure.{u, v, w, x} L) (sort : L.SortType) :=
  (i : ι) → (M i).Carrier sort

instance representativeNonempty (sort : L.SortType) :
    Nonempty (Representative U M sort) :=
  inferInstanceAs (Nonempty ((i : ι) → (M i).Carrier sort))

/-- The bounded ultralimit of the coordinate nonnegative distances. -/
def representativeNNDist (sort : L.SortType)
    (a b : Representative U M sort) : ℝ≥0 :=
  BoundedNNRealUltralimit.lim U (L.metricBound sort)
    (fun i ↦ nndist (a i) (b i))
    (fun i ↦ (M i).diameter_le sort (a i) (b i))

@[simp]
theorem representativeNNDist_self (sort : L.SortType)
    (a : Representative U M sort) :
    representativeNNDist U M sort a a = 0 := by
  apply BoundedNNRealUltralimit.eq_of_tendsto
  simp

theorem representativeNNDist_comm (sort : L.SortType)
    (a b : Representative U M sort) :
    representativeNNDist U M sort a b =
      representativeNNDist U M sort b a := by
  apply BoundedNNRealUltralimit.congr
  exact Filter.Eventually.of_forall fun i ↦ nndist_comm (a i) (b i)

theorem representativeNNDist_triangle (sort : L.SortType)
    (a b c : Representative U M sort) :
    representativeNNDist U M sort a c ≤
      representativeNNDist U M sort a b +
        representativeNNDist U M sort b c := by
  apply BoundedNNRealUltralimit.le_add
  exact Filter.Eventually.of_forall fun i ↦ nndist_triangle (a i) (b i) (c i)

/-- Representative families carry the ultralimit pseudometric. -/
instance representativePseudoMetricSpace (sort : L.SortType) :
    PseudoMetricSpace (Representative U M sort) where
  dist a b := representativeNNDist U M sort a b
  dist_self a := by simp
  dist_comm := by
    intro a b
    exact_mod_cast representativeNNDist_comm U M sort a b
  dist_triangle := by
    intro a b c
    exact_mod_cast representativeNNDist_triangle U M sort a b c

@[simp]
theorem nndist_representative_eq (sort : L.SortType)
    (a b : Representative U M sort) :
    nndist a b = representativeNNDist U M sort a b := by
  apply NNReal.eq
  rw [coe_nndist]
  rfl

/-- Coordinate nonnegative distances converge to the representative
ultralimit distance. -/
theorem tendsto_coordinateNNDist (sort : L.SortType)
    (a b : Representative U M sort) :
    Tendsto (fun i ↦ nndist (a i) (b i)) U (𝓝 (nndist a b)) := by
  rw [nndist_representative_eq]
  exact BoundedNNRealUltralimit.tendsto_lim U (L.metricBound sort)
    (fun i ↦ nndist (a i) (b i))
    (fun i ↦ (M i).diameter_le sort (a i) (b i))

/-- The representative pseudometric retains the signature's sort bound. -/
theorem representativeNNDist_le (sort : L.SortType)
    (a b : Representative U M sort) :
    nndist a b ≤ L.metricBound sort := by
  rw [nndist_representative_eq]
  exact BoundedNNRealUltralimit.lim_le U (L.metricBound sort)
    (fun i ↦ nndist (a i) (b i))
    (fun i ↦ (M i).diameter_le sort (a i) (b i))

/-- Evaluate an assignment of representative families at one factor. -/
def coordinateAssignment {arity : ℕ} {domain : Context L arity}
    (a : Assignment (Representative U M) domain) (i : ι) :
    (M i).Assignment domain :=
  fun j ↦ a j i

@[simp]
theorem coordinateAssignment_cons {arity : ℕ} {domain : Context L arity}
    {sort : L.SortType} (value : Representative U M sort)
    (a : Assignment (Representative U M) domain) (i : ι) :
    coordinateAssignment U M (Fin.cons value a) i =
      (Fin.cons (value i) (coordinateAssignment U M a i) :
        (M i).Assignment (Context.cons sort domain)) := by
  funext j
  exact Fin.cases rfl (fun _ ↦ rfl) j

/-- Coordinate tuple distances converge to the tuple distance induced by the
representative pseudometrics. -/
theorem tendsto_coordinateTupleNNDist {arity : ℕ}
    {domain : Context L arity}
    (a b : Assignment (Representative U M) domain) :
    Tendsto
      (fun i ↦ tupleNNDist (M i).Carrier
        (coordinateAssignment U M a i) (coordinateAssignment U M b i)) U
      (𝓝 (tupleNNDist (Representative U M) a b)) := by
  letI : ContinuousSup ℝ≥0 := ⟨continuous_max⟩
  apply Tendsto.finset_sup_nhds_apply
  intro j _
  exact tendsto_coordinateNNDist U M (domain j) (a j) (b j)

/-- Coordinatewise interpretation of a function symbol on representatives. -/
def functionInterpretation {arity : ℕ} {domain : Context L arity}
    {codomain : L.SortType}
    (symbol : L.Function domain codomain)
    (a : Assignment (Representative U M) domain) :
    Representative U M codomain :=
  fun i ↦ (M i).functionInterpretation symbol (coordinateAssignment U M a i)

/-- A predicate symbol is interpreted by the truth-value ultralimit of its
coordinate interpretations. -/
def predicateInterpretation {arity : ℕ} {domain : Context L arity}
    (symbol : L.Predicate domain)
    (a : Assignment (Representative U M) domain) : TruthValue :=
  TruthValue.ultralimit U fun i ↦
    (M i).predicateInterpretation symbol (coordinateAssignment U M a i)

/-- Coordinatewise function interpretations retain exactly the signature's
prescribed modulus on the representative pseudometric. -/
theorem functionInterpretation_control {arity : ℕ}
    {domain : Context L arity} {codomain : L.SortType}
    (symbol : L.Function domain codomain)
    (a b : Assignment (Representative U M) domain) :
    nndist (functionInterpretation U M symbol a)
        (functionInterpretation U M symbol b) ≤
      L.functionModulus symbol (tupleNNDist (Representative U M) a b) := by
  apply (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    ((tendsto_coordinateNNDist U M codomain
      (functionInterpretation U M symbol a)
      (functionInterpretation U M symbol b)).prodMk_nhds
    ((L.functionModulus_continuous symbol).continuousAt.tendsto.comp
      (tendsto_coordinateTupleNNDist U M a b)))
  exact Filter.Eventually.of_forall fun i ↦
    (M i).function_control symbol
      (coordinateAssignment U M a i) (coordinateAssignment U M b i)

/-- Ultralimit predicate interpretations retain exactly the signature's
prescribed modulus on the representative pseudometric. -/
theorem predicateInterpretation_control {arity : ℕ}
    {domain : Context L arity} (symbol : L.Predicate domain)
    (a b : Assignment (Representative U M) domain) :
    nndist (predicateInterpretation U M symbol a)
        (predicateInterpretation U M symbol b) ≤
      L.predicateModulus symbol (tupleNNDist (Representative U M) a b) := by
  let pa : ι → TruthValue := fun i ↦
    (M i).predicateInterpretation symbol (coordinateAssignment U M a i)
  let pb : ι → TruthValue := fun i ↦
    (M i).predicateInterpretation symbol (coordinateAssignment U M b i)
  apply (isClosed_le continuous_fst continuous_snd).mem_of_tendsto
    (((Ultralimit.tendsto_along U pa).nndist
      (Ultralimit.tendsto_along U pb)).prodMk_nhds
    ((L.predicateModulus_continuous symbol).continuousAt.tendsto.comp
      (tendsto_coordinateTupleNNDist U M a b)))
  exact Filter.Eventually.of_forall fun i ↦
    (M i).predicate_control symbol
      (coordinateAssignment U M a i) (coordinateAssignment U M b i)

/-- The raw many-sorted metric reduced product.  Its carriers are not yet
separated, as expected: two representatives can have ultralimit distance
zero without being equal pointwise. -/
def rawPrestructure : Prestructure.{u, v, w, max x κ} L where
  Carrier := Representative U M
  diameter_le := representativeNNDist_le U M
  functionInterpretation := functionInterpretation U M
  predicateInterpretation := predicateInterpretation U M
  function_control := functionInterpretation_control U M
  predicate_control := predicateInterpretation_control U M

/-- The separated metric reduced product. -/
def reducedProduct : Structure.{u, v, w, max x κ} L :=
  (rawPrestructure U M).separation

/-- Choose representatives for a finite assignment in the separated reduced
product. -/
noncomputable def reducedAssignmentOut {arity : ℕ}
    {domain : Context L arity}
    (a : (reducedProduct U M).toPrestructure.Assignment domain) :
    (rawPrestructure U M).Assignment domain :=
  (rawPrestructure U M).separatedAssignmentOut a

@[simp]
theorem separationEmbedding_mapAssignment_reducedAssignmentOut {arity : ℕ}
    {domain : Context L arity}
    (a : (reducedProduct U M).toPrestructure.Assignment domain) :
    (rawPrestructure U M).separationEmbedding.mapAssignment
      (reducedAssignmentOut U M a) = a := by
  simpa only [reducedProduct, reducedAssignmentOut, Embedding.mapAssignment,
    Prestructure.separationEmbedding, Prestructure.toSeparatedCarrier] using
    (rawPrestructure U M).toSeparatedAssignment_separatedAssignmentOut a

/-- The complete metric reduced product. -/
def completedReducedProduct : Structure.{u, v, w, max x κ} L :=
  (rawPrestructure U M).completion

/-- The completed reduced product is complete in every sort, independently of
the ultrafilter and without any completeness assumption on the factors. -/
instance completedReducedProductCompleteSpace (sort : L.SortType) :
    CompleteSpace ((completedReducedProduct U M).Carrier sort) :=
  show CompleteSpace ((rawPrestructure U M).CompletedCarrier sort) from
    inferInstance

section Diagonal

variable (N : Prestructure.{u, v, w, x} L)

/-- The constant-family map into the raw reduced product. -/
def diagonalRaw :
    Embedding N (rawPrestructure U (fun _ : ι ↦ N)) where
  toFun := fun _ value _ ↦ value
  isometry := by
    intro sort
    rw [isometry_iff_nndist_eq]
    intro a b
    change representativeNNDist U (fun _ : ι ↦ N) sort
      (fun _ ↦ a) (fun _ ↦ b) = nndist a b
    rw [representativeNNDist]
    exact BoundedNNRealUltralimit.const U (L.metricBound sort) (nndist a b)
      (N.diameter_le sort a b)
  map_function := by
    intro arity domain codomain symbol arguments
    funext i
    rfl
  map_predicate := by
    intro arity domain symbol arguments
    change N.predicateInterpretation symbol arguments =
      TruthValue.ultralimit U (fun _ : ι ↦
        N.predicateInterpretation symbol arguments)
    symm
    exact Ultralimit.const U (N.predicateInterpretation symbol arguments)

@[simp]
theorem coordinateAssignment_diagonalRaw_mapAssignment {arity : ℕ}
    {domain : Context L arity} (a : N.Assignment domain) (i : ι) :
    coordinateAssignment U (fun _ : ι ↦ N)
      ((diagonalRaw U N).mapAssignment a) i = a :=
  rfl

/-- The diagonal embedding into the separated reduced product. -/
noncomputable def diagonalReduced :
    Embedding N (reducedProduct U (fun _ : ι ↦ N)).toPrestructure :=
  ((rawPrestructure U (fun _ : ι ↦ N)).separationEmbedding).comp
    (diagonalRaw U N)

/-- The diagonal embedding into the completed reduced product. -/
noncomputable def diagonalCompleted :
    Embedding N (completedReducedProduct U (fun _ : ι ↦ N)).toPrestructure :=
  ((rawPrestructure U (fun _ : ι ↦ N)).completionEmbedding).comp
    (diagonalRaw U N)

end Diagonal

end ReducedProduct

end

end ContinuousLogic
