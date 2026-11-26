import ContinuousLogic.Morphisms
import Mathlib.Topology.MetricSpace.Completion

/-!
# Separation quotients and metric completions

Every continuous prestructure has a sortwise zero-distance quotient and a
sortwise metric completion.  Function and predicate interpretations descend
to the quotient and extend uniquely across the dense completion map.  The
global continuity required to retain the signature's exact direct controls is
part of `Signature`.
-/

namespace ContinuousLogic

open scoped NNReal

universe u v w x y z

namespace DistanceControl

/-- A dense uniform extension retains an exact direct distance control when
the control is continuous on its whole domain. -/
theorem controls_uniformlyExtend
    {α : Type u} {β : Type v} {γ : Type w}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    [CompleteSpace γ] [T0Space γ]
    (ω : DistanceControl) (hω : Continuous ω.toFun)
    (e : α → β) (he : Isometry e) (hdense : DenseRange e)
    (f : α → γ) (hf : ω.Controls f) :
    ω.Controls
      (IsDenseInducing.extend
        (he.isUniformInducing.isDenseInducing hdense) f) := by
  let ψ := IsDenseInducing.extend
    (he.isUniformInducing.isDenseInducing hdense) f
  have hψ : UniformContinuous ψ :=
    uniformContinuous_uniformly_extend he.isUniformInducing hdense hf.uniformContinuous
  intro x y
  change nndist (ψ x) (ψ y) ≤ ω (nndist x y)
  apply isClosed_property2
    (p := fun x y : β ↦ nndist (ψ x) (ψ y) ≤ ω (nndist x y)) hdense
  · exact isClosed_le
      ((hψ.continuous.comp continuous_fst).nndist
        (hψ.continuous.comp continuous_snd))
      (hω.comp (continuous_fst.nndist continuous_snd))
  · intro a b
    rw [show ψ (e a) = f a by
          exact uniformly_extend_of_ind he.isUniformInducing hdense
            hf.uniformContinuous a,
      show ψ (e b) = f b by
          exact uniformly_extend_of_ind he.isUniformInducing hdense
            hf.uniformContinuous b,
      he.nndist_eq]
    exact hf a b

end DistanceControl

namespace Prestructure

/-- The separated carrier attached to a sort of a prestructure. -/
abbrev SeparatedCarrier {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :=
  SeparationQuotient (M.Carrier sort)

/-- The canonical projection to a separated carrier. -/
def toSeparatedCarrier {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :
    M.Carrier sort → M.SeparatedCarrier sort :=
  SeparationQuotient.mk

/-- A representative of every point in a separated assignment. -/
noncomputable def separatedAssignmentOut {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity}
    (a : ContinuousLogic.Assignment M.SeparatedCarrier Γ) : M.Assignment Γ :=
  fun i ↦ (a i).out

/-- The coordinatewise separation projection on assignments. -/
def toSeparatedAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity} :
    M.Assignment Γ → ContinuousLogic.Assignment M.SeparatedCarrier Γ :=
  fun a i ↦ SeparationQuotient.mk (a i)

@[simp]
theorem toSeparatedAssignment_separatedAssignmentOut {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity}
    (a : ContinuousLogic.Assignment M.SeparatedCarrier Γ) :
    M.toSeparatedAssignment (M.separatedAssignmentOut a) = a := by
  funext i
  exact Quotient.out_eq (a i)

theorem tupleNNDist_separatedAssignmentOut {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity}
    (a b : ContinuousLogic.Assignment M.SeparatedCarrier Γ) :
    tupleNNDist M.Carrier (M.separatedAssignmentOut a) (M.separatedAssignmentOut b) =
      tupleNNDist M.SeparatedCarrier a b := by
  apply Finset.sup_congr rfl
  intro i _
  apply NNReal.eq
  change dist (a i).out (b i).out = dist (a i) (b i)
  calc
    _ = dist (SeparationQuotient.mk (a i).out)
        (SeparationQuotient.mk (b i).out) :=
      (SeparationQuotient.dist_mk (a i).out (b i).out).symm
    _ = _ := congrArg₂ dist (Quotient.out_eq (a i)) (Quotient.out_eq (b i))

theorem tupleNNDist_separatedAssignmentOut_toSeparatedAssignment_eq_zero
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity : ℕ} {Γ : Context L arity} (a : M.Assignment Γ) :
    tupleNNDist M.Carrier
        (M.separatedAssignmentOut (M.toSeparatedAssignment a)) a = 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    have hmk : SeparationQuotient.mk
        ((M.toSeparatedAssignment a i).out) =
        SeparationQuotient.mk (a i) := by
      exact (Quotient.out_eq (M.toSeparatedAssignment a i)).trans rfl
    exact (Metric.inseparable_iff_nndist.mp
      (SeparationQuotient.mk_eq_mk.mp hmk)).le
  · exact zero_le _

/-- The separated quotient of a continuous prestructure. -/
noncomputable def separation {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Structure.{u, v, w, x} L where
  Carrier := M.SeparatedCarrier
  diameter_le sort x y := by
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact_mod_cast M.diameter_le sort x.out y.out
  functionInterpretation symbol a :=
    SeparationQuotient.mk (M.functionInterpretation symbol (M.separatedAssignmentOut a))
  predicateInterpretation symbol a :=
    M.predicateInterpretation symbol (M.separatedAssignmentOut a)
  function_control symbol a b := by
    rw [show nndist
        (SeparationQuotient.mk
          (M.functionInterpretation symbol (M.separatedAssignmentOut a)))
        (SeparationQuotient.mk
          (M.functionInterpretation symbol (M.separatedAssignmentOut b))) =
        nndist (M.functionInterpretation symbol (M.separatedAssignmentOut a))
          (M.functionInterpretation symbol (M.separatedAssignmentOut b)) by
      apply NNReal.eq
      exact SeparationQuotient.dist_mk
        (M.functionInterpretation symbol (M.separatedAssignmentOut a))
        (M.functionInterpretation symbol (M.separatedAssignmentOut b))]
    simpa [M.tupleNNDist_separatedAssignmentOut a b] using
      M.function_control symbol (M.separatedAssignmentOut a) (M.separatedAssignmentOut b)
  predicate_control symbol a b := by
    simpa [M.tupleNNDist_separatedAssignmentOut a b] using
      M.predicate_control symbol (M.separatedAssignmentOut a) (M.separatedAssignmentOut b)
  eq_of_nndist_eq_zero h := nndist_eq_zero.mp h

theorem separation_function_toSeparatedAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) (a : M.Assignment domain) :
    M.separation.functionInterpretation symbol (M.toSeparatedAssignment a) =
      SeparationQuotient.mk (M.functionInterpretation symbol a) := by
  apply SeparationQuotient.mk_eq_mk.mpr
  rw [Metric.inseparable_iff_nndist]
  apply le_antisymm
  · exact (M.function_control symbol _ a).trans <| by
      rw [M.tupleNNDist_separatedAssignmentOut_toSeparatedAssignment_eq_zero a]
      simp
  · exact zero_le _

theorem separation_predicate_toSeparatedAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity domain}
    (symbol : L.Predicate (arity := arity) domain) (a : M.Assignment domain) :
    M.separation.predicateInterpretation symbol (M.toSeparatedAssignment a) =
      M.predicateInterpretation symbol a := by
  apply nndist_eq_zero.mp
  apply le_antisymm
  · exact (M.predicate_control symbol _ a).trans <| by
      rw [M.tupleNNDist_separatedAssignmentOut_toSeparatedAssignment_eq_zero a]
      simp
  · exact zero_le _

/-- The canonical exact map from a prestructure to its separation quotient. -/
noncomputable def separationEmbedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Embedding M M.separation.toPrestructure where
  toFun := M.toSeparatedCarrier
  isometry := fun _ ↦ Isometry.of_dist_eq SeparationQuotient.dist_mk
  map_function symbol a := (M.separation_function_toSeparatedAssignment symbol a).symm
  map_predicate symbol a := (M.separation_predicate_toSeparatedAssignment symbol a).symm

/-- The metric completion of a separated carrier. -/
abbrev CompletedCarrier {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :=
  UniformSpace.Completion (M.SeparatedCarrier sort)

/-- The canonical map from the original carrier into its separated
completion. -/
def toCompletedCarrier {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :
    M.Carrier sort → M.CompletedCarrier sort :=
  fun x ↦ (SeparationQuotient.mk x : M.SeparatedCarrier sort)

/-- The canonical coordinatewise map on assignments. -/
def toCompletedAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity} :
    M.Assignment Γ → ContinuousLogic.Assignment M.CompletedCarrier Γ :=
  fun a i ↦ M.toCompletedCarrier (Γ i) (a i)

theorem toCompletedCarrier_isometry {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :
    Isometry (M.toCompletedCarrier sort) :=
  UniformSpace.Completion.coe_isometry.comp <|
    Isometry.of_dist_eq SeparationQuotient.dist_mk

theorem denseRange_toCompletedCarrier {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType) :
    DenseRange (M.toCompletedCarrier sort) :=
  UniformSpace.Completion.denseRange_coe.comp
    SeparationQuotient.surjective_mk.denseRange
    (UniformSpace.Completion.continuous_coe (M.SeparatedCarrier sort))

theorem denseRange_toCompletedAssignment {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity} :
    DenseRange (M.toCompletedAssignment (Γ := Γ)) := by
  exact DenseRange.piMap fun i ↦ M.denseRange_toCompletedCarrier (Γ i)

theorem toCompletedAssignment_isometry {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity : ℕ} {Γ : Context L arity} :
    Isometry (M.toCompletedAssignment (Γ := Γ)) := by
  rw [isometry_iff_nndist_eq]
  intro a b
  simp only [nndist_pi_def]
  apply Finset.sup_congr rfl
  intro i _
  exact (M.toCompletedCarrier_isometry (Γ i)).nndist_eq (a i) (b i)

/-- Extension of a function-symbol interpretation to completed carriers. -/
noncomputable def completedFunctionInterpretation {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) :
    ContinuousLogic.Assignment M.CompletedCarrier domain → M.CompletedCarrier codomain :=
  let f : M.Assignment domain → M.CompletedCarrier codomain :=
    fun a ↦ M.toCompletedCarrier codomain (M.functionInterpretation symbol a)
  IsDenseInducing.extend
    ((M.toCompletedAssignment_isometry (Γ := domain)).isUniformInducing.isDenseInducing
      M.denseRange_toCompletedAssignment) f

theorem completedFunctionInterpretation_uniformContinuous {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) :
    UniformContinuous (M.completedFunctionInterpretation symbol) := by
  apply uniformContinuous_uniformly_extend
    (M.toCompletedAssignment_isometry (Γ := domain)).isUniformInducing
    M.denseRange_toCompletedAssignment
  exact (M.toCompletedCarrier_isometry codomain).uniformContinuous.comp
    (M.function_controls symbol).uniformContinuous

theorem completedFunctionInterpretation_controls
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) :
    (L.functionModulus symbol).Controls (M.completedFunctionInterpretation symbol) := by
  simpa [completedFunctionInterpretation] using DistanceControl.controls_uniformlyExtend
    (L.functionModulus symbol) (L.functionModulus_continuous symbol)
    (M.toCompletedAssignment (Γ := domain)) M.toCompletedAssignment_isometry
    M.denseRange_toCompletedAssignment
    (fun a ↦ M.toCompletedCarrier codomain (M.functionInterpretation symbol a))
    (by
      intro a b
      rw [(M.toCompletedCarrier_isometry codomain).nndist_eq]
      exact M.function_control symbol a b)

theorem completedFunctionInterpretation_toCompletedAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity domain codomain}
    (symbol : L.Function (arity := arity) domain codomain) (a : M.Assignment domain) :
    M.completedFunctionInterpretation symbol (M.toCompletedAssignment a) =
      M.toCompletedCarrier codomain (M.functionInterpretation symbol a) := by
  apply uniformly_extend_of_ind
    (M.toCompletedAssignment_isometry (Γ := domain)).isUniformInducing
    M.denseRange_toCompletedAssignment
  exact (M.toCompletedCarrier_isometry codomain).uniformContinuous.comp
    (M.function_controls symbol).uniformContinuous

/-- Extension of a predicate-symbol interpretation to completed carriers. -/
noncomputable def completedPredicateInterpretation {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) {arity domain}
    (symbol : L.Predicate (arity := arity) domain) :
    ContinuousLogic.Assignment M.CompletedCarrier domain → TruthValue :=
  IsDenseInducing.extend
    ((M.toCompletedAssignment_isometry (Γ := domain)).isUniformInducing.isDenseInducing
      M.denseRange_toCompletedAssignment)
    (M.predicateInterpretation symbol)

theorem completedPredicateInterpretation_toCompletedAssignment
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity domain} (symbol : L.Predicate (arity := arity) domain)
    (a : M.Assignment domain) :
    M.completedPredicateInterpretation symbol (M.toCompletedAssignment a) =
      M.predicateInterpretation symbol a := by
  apply uniformly_extend_of_ind
    (M.toCompletedAssignment_isometry (Γ := domain)).isUniformInducing
    M.denseRange_toCompletedAssignment
  exact (M.predicate_controls symbol).uniformContinuous

theorem completedPredicateInterpretation_controls
    {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)
    {arity domain} (symbol : L.Predicate (arity := arity) domain) :
    (L.predicateModulus symbol).Controls (M.completedPredicateInterpretation symbol) := by
  simpa [completedPredicateInterpretation] using DistanceControl.controls_uniformlyExtend
    (L.predicateModulus symbol) (L.predicateModulus_continuous symbol)
    (M.toCompletedAssignment (Γ := domain)) M.toCompletedAssignment_isometry
    M.denseRange_toCompletedAssignment (M.predicateInterpretation symbol)
    (M.predicate_controls symbol)

theorem completedCarrier_diameter_le {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) (sort : L.SortType)
    (x y : M.CompletedCarrier sort) :
    nndist x y ≤ L.metricBound sort := by
  apply isClosed_property2
    (p := fun x y : M.CompletedCarrier sort ↦
      nndist x y ≤ L.metricBound sort)
    (M.denseRange_toCompletedCarrier sort)
  · exact isClosed_le continuous_nndist continuous_const
  · intro a b
    rw [(M.toCompletedCarrier_isometry sort).nndist_eq]
    exact M.diameter_le sort a b

/-- The sortwise separated metric completion of a prestructure. -/
noncomputable def completion {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Structure.{u, v, w, x} L where
  Carrier := M.CompletedCarrier
  carrierNonempty sort := by
    exact (UniformSpace.Completion.nonempty_completion_iff
      (α := M.SeparatedCarrier sort)).mpr inferInstance
  diameter_le := M.completedCarrier_diameter_le
  functionInterpretation := M.completedFunctionInterpretation
  predicateInterpretation := M.completedPredicateInterpretation
  function_control := M.completedFunctionInterpretation_controls
  predicate_control := M.completedPredicateInterpretation_controls
  eq_of_nndist_eq_zero h := nndist_eq_zero.mp h

/-- The canonical dense exact embedding into the metric completion. -/
noncomputable def completionEmbedding {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Embedding M M.completion.toPrestructure where
  toFun := M.toCompletedCarrier
  isometry := M.toCompletedCarrier_isometry
  map_function symbol a :=
    (M.completedFunctionInterpretation_toCompletedAssignment symbol a).symm
  map_predicate symbol a :=
    (M.completedPredicateInterpretation_toCompletedAssignment symbol a).symm

end Prestructure

namespace Embedding

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, x} L}
  {N : Prestructure.{u, v, w, y} L}

/-- The map induced by an exact embedding on zero-distance quotients. -/
noncomputable def separationMapCarrier (f : Embedding M N) (sort : L.SortType) :
    M.SeparatedCarrier sort → N.SeparatedCarrier sort :=
  SeparationQuotient.map (f sort)

theorem separationMapCarrier_isometry (f : Embedding M N) (sort : L.SortType) :
    Isometry (f.separationMapCarrier sort) := by
  rw [isometry_iff_dist_eq]
  intro x y
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk y
  rw [separationMapCarrier, SeparationQuotient.map_mk
      (f.isometry sort).uniformContinuous,
    SeparationQuotient.map_mk (f.isometry sort).uniformContinuous,
    SeparationQuotient.dist_mk, SeparationQuotient.dist_mk,
    (f.isometry sort).dist_eq]

@[simp]
theorem separationMapCarrier_id (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) :
    (Embedding.id M).separationMapCarrier sort = fun x ↦ x := by
  change SeparationQuotient.map
    (_root_.id : M.Carrier sort → M.Carrier sort) = _root_.id
  exact SeparationQuotient.map_id

theorem separationMapCarrier_comp
    {P : Prestructure.{u, v, w, z} L} (g : Embedding N P) (f : Embedding M N)
    (sort : L.SortType) :
    (g.comp f).separationMapCarrier sort =
      g.separationMapCarrier sort ∘ f.separationMapCarrier sort := by
  symm
  exact SeparationQuotient.map_comp
    (f.isometry sort).uniformContinuous (g.isometry sort).uniformContinuous

@[simp]
theorem separationMapAssignment_toSeparatedAssignment (f : Embedding M N)
    {arity : ℕ} {Γ : Context L arity} (a : M.Assignment Γ) :
    (fun i ↦ f.separationMapCarrier (Γ i) (M.toSeparatedAssignment a i)) =
      N.toSeparatedAssignment (f.mapAssignment a) := by
  funext i
  exact SeparationQuotient.map_mk (f.isometry (Γ i)).uniformContinuous (a i)

/-- Separation is functorial on exact embeddings. -/
noncomputable def separation (f : Embedding M N) :
    Embedding M.separation.toPrestructure N.separation.toPrestructure where
  toFun := f.separationMapCarrier
  isometry := f.separationMapCarrier_isometry
  map_function := by
    intro arity domain codomain symbol a
    rw [← M.toSeparatedAssignment_separatedAssignmentOut a]
    rw [M.separation_function_toSeparatedAssignment,
      separationMapCarrier, SeparationQuotient.map_mk
        (f.isometry codomain).uniformContinuous,
      f.separationMapAssignment_toSeparatedAssignment,
      N.separation_function_toSeparatedAssignment,
      f.map_function]
    rfl
  map_predicate := by
    intro arity domain symbol a
    rw [← M.toSeparatedAssignment_separatedAssignmentOut a]
    rw [M.separation_predicate_toSeparatedAssignment,
      f.separationMapAssignment_toSeparatedAssignment,
      N.separation_predicate_toSeparatedAssignment,
      f.map_predicate]
    rfl

/-- The map induced on completed separated carriers. -/
noncomputable def completionMapCarrier (f : Embedding M N) (sort : L.SortType) :
    M.CompletedCarrier sort → N.CompletedCarrier sort :=
  UniformSpace.Completion.map (f.separationMapCarrier sort)

theorem completionMapCarrier_isometry (f : Embedding M N) (sort : L.SortType) :
    Isometry (f.completionMapCarrier sort) := by
  rw [isometry_iff_nndist_eq]
  intro x y
  apply isClosed_property2
    (p := fun x y : M.CompletedCarrier sort ↦
      nndist (f.completionMapCarrier sort x) (f.completionMapCarrier sort y) =
        nndist x y)
    UniformSpace.Completion.denseRange_coe
  · exact isClosed_eq
      ((UniformSpace.Completion.continuous_map.comp continuous_fst).nndist
        (UniformSpace.Completion.continuous_map.comp continuous_snd))
      (continuous_fst.nndist continuous_snd)
  · intro a b
    rw [completionMapCarrier, UniformSpace.Completion.map_coe
        (f.separationMapCarrier_isometry sort).uniformContinuous,
      UniformSpace.Completion.map_coe
        (f.separationMapCarrier_isometry sort).uniformContinuous]
    apply NNReal.eq
    change dist (↑(f.separationMapCarrier sort a) : N.CompletedCarrier sort)
        (↑(f.separationMapCarrier sort b) : N.CompletedCarrier sort) =
      dist (↑a : M.CompletedCarrier sort) (↑b : M.CompletedCarrier sort)
    rw [UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
    exact (f.separationMapCarrier_isometry sort).dist_eq a b

/-- Mapping then entering the completion agrees with entering the target
completion after applying the original embedding. -/
theorem completionMapCarrier_toCompletedCarrier (f : Embedding M N)
    (sort : L.SortType) (x : M.Carrier sort) :
    f.completionMapCarrier sort (M.toCompletedCarrier sort x) =
      N.toCompletedCarrier sort (f sort x) := by
  rw [completionMapCarrier, Prestructure.toCompletedCarrier,
    UniformSpace.Completion.map_coe
      (f.separationMapCarrier_isometry sort).uniformContinuous,
    separationMapCarrier, SeparationQuotient.map_mk
      (f.isometry sort).uniformContinuous]
  rfl

@[simp]
theorem completionMapCarrier_id (M : Prestructure.{u, v, w, x} L)
    (sort : L.SortType) :
    (Embedding.id M).completionMapCarrier sort = fun x ↦ x := by
  rw [completionMapCarrier, separationMapCarrier_id]
  exact UniformSpace.Completion.map_id

theorem completionMapCarrier_comp
    {P : Prestructure.{u, v, w, z} L} (g : Embedding N P) (f : Embedding M N)
    (sort : L.SortType) :
    (g.comp f).completionMapCarrier sort =
      g.completionMapCarrier sort ∘ f.completionMapCarrier sort := by
  change UniformSpace.Completion.map ((g.comp f).separationMapCarrier sort) =
    UniformSpace.Completion.map (g.separationMapCarrier sort) ∘
      UniformSpace.Completion.map (f.separationMapCarrier sort)
  rw [separationMapCarrier_comp]
  symm
  exact UniformSpace.Completion.map_comp
    (g.separationMapCarrier_isometry sort).uniformContinuous
    (f.separationMapCarrier_isometry sort).uniformContinuous

/-- The coordinatewise action of the completion map on assignments. -/
noncomputable def completionMapAssignment (f : Embedding M N) {arity : ℕ}
    {Γ : Context L arity} :
    ContinuousLogic.Assignment M.CompletedCarrier Γ →
      ContinuousLogic.Assignment N.CompletedCarrier Γ :=
  fun a i ↦ f.completionMapCarrier (Γ i) (a i)

theorem completionMapAssignment_continuous (f : Embedding M N) {arity : ℕ}
    {Γ : Context L arity} :
    Continuous (f.completionMapAssignment (Γ := Γ)) := by
  apply continuous_pi
  intro i
  exact (f.completionMapCarrier_isometry (Γ i)).continuous.comp (continuous_apply i)

@[simp]
theorem completionMapAssignment_toCompletedAssignment (f : Embedding M N)
    {arity : ℕ} {Γ : Context L arity} (a : M.Assignment Γ) :
    f.completionMapAssignment (M.toCompletedAssignment a) =
      N.toCompletedAssignment (f.mapAssignment a) := by
  funext i
  exact f.completionMapCarrier_toCompletedCarrier (Γ i) (a i)

/-- Metric completion is functorial on exact structure embeddings. -/
noncomputable def completion (f : Embedding M N) :
    Embedding M.completion.toPrestructure N.completion.toPrestructure where
  toFun := f.completionMapCarrier
  isometry := f.completionMapCarrier_isometry
  map_function := by
    intro arity domain codomain symbol
    apply isClosed_property
      (p := fun a : ContinuousLogic.Assignment M.CompletedCarrier domain ↦
        f.completionMapCarrier codomain (M.completedFunctionInterpretation symbol a) =
          N.completedFunctionInterpretation symbol (f.completionMapAssignment a))
      (M.denseRange_toCompletedAssignment (Γ := domain))
    · exact isClosed_eq
        ((f.completionMapCarrier_isometry codomain).continuous.comp
          (M.completedFunctionInterpretation_uniformContinuous symbol).continuous)
        ((N.completedFunctionInterpretation_uniformContinuous symbol).continuous.comp
          (f.completionMapAssignment_continuous (Γ := domain)))
    · intro a
      rw [M.completedFunctionInterpretation_toCompletedAssignment,
        f.completionMapCarrier_toCompletedCarrier,
        f.completionMapAssignment_toCompletedAssignment,
        N.completedFunctionInterpretation_toCompletedAssignment,
        f.map_function]
      rfl
  map_predicate := by
    intro arity domain symbol
    apply isClosed_property
      (p := fun a : ContinuousLogic.Assignment M.CompletedCarrier domain ↦
        M.completedPredicateInterpretation symbol a =
          N.completedPredicateInterpretation symbol (f.completionMapAssignment a))
      (M.denseRange_toCompletedAssignment (Γ := domain))
    · exact isClosed_eq
        (M.completedPredicateInterpretation_controls symbol).uniformContinuous.continuous
        ((N.completedPredicateInterpretation_controls symbol).uniformContinuous.continuous.comp
          (f.completionMapAssignment_continuous (Γ := domain)))
    · intro a
      rw [M.completedPredicateInterpretation_toCompletedAssignment,
        f.completionMapAssignment_toCompletedAssignment,
        N.completedPredicateInterpretation_toCompletedAssignment,
        f.map_predicate]
      rfl

end Embedding

end ContinuousLogic
