import ContinuousLogic.Elementary.TarskiVaught
import ContinuousLogic.Syntax.CountableEncoding
import Mathlib.Topology.Metrizable.Basic

/-!
# Downward Löwenheim--Skolem witness hulls

This module constructs an omega-stage hull closed under all finite function
applications and approximate rational quantifier witnesses, proves that its
raw range and metric closure are elementary, and records the explicit
countability assumptions yielding a separable closed hull.
-/

namespace ContinuousLogic

noncomputable section

open TopologicalSpace

universe u v w x

/-- Direction of an approximate quantifier-witness request. -/
inductive ApproximationDirection where
  | supremum
  | infimum
  deriving DecidableEq, Countable

/-- The positive error used by the request at precision `n`. -/
def witnessError (precision : ℕ) : ℝ :=
  1 / ((precision : ℝ) + 1)

theorem witnessError_pos (precision : ℕ) : 0 < witnessError precision := by
  unfold witnessError
  positivity

/-- A sortwise family of names for points in one ambient structure. -/
structure WitnessIndexing {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) where
  Index : L.SortType → Type (max u v w x)
  indexNonempty : ∀ sort, Nonempty (Index sort)
  point : ∀ sort, Index sort → M.Carrier sort

namespace WitnessIndexing

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}

/-- Start from an arbitrary sort-indexed family of named parameters, adding
one harmless ambient point per sort to retain nonemptiness. -/
def ofParameters {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) : WitnessIndexing M where
  Index sort := Parameter sort ⊕ Unit
  indexNonempty _ := ⟨Sum.inr ()⟩
  point sort
    | .inl name => parameter sort name
    | .inr _ => Classical.arbitrary _

/-- Every named parameter occurs in the initial indexing. -/
@[simp]
theorem ofParameters_point {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    (sort : L.SortType) (name : Parameter sort) :
    (ofParameters parameter).point sort (Sum.inl name) = parameter sort name :=
  rfl

/-- Countable parameter families give a countable initial indexing. -/
@[reducible] def countable_ofParameters_index
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    [∀ sort, Countable (Parameter sort)] (sort : L.SortType) :
    Countable ((ofParameters parameter).Index sort) := by
  change Countable (Parameter sort ⊕ Unit)
  infer_instance

/-- A request to evaluate one function symbol on a tuple from the current
stage. -/
structure FunctionRequest (current : WitnessIndexing M)
    (codomain : L.SortType) where
  arity : ℕ
  domain : Context L arity
  symbol : L.Function domain codomain
  arguments : ∀ i, current.Index (domain i)

namespace FunctionRequest

/-- A dependent code exposing the data of a function request for
countability arguments. -/
def code {current : WitnessIndexing M} {codomain : L.SortType}
    (request : FunctionRequest current codomain) :
    Σ arity : ℕ, Σ domain : Context L arity,
      L.Function domain codomain × (∀ i, current.Index (domain i)) :=
  ⟨request.arity, request.domain, request.symbol, request.arguments⟩

theorem code_injective {current : WitnessIndexing M} {codomain : L.SortType} :
    Function.Injective
      (code : FunctionRequest current codomain →
        Σ arity : ℕ, Σ domain : Context L arity,
          L.Function domain codomain × (∀ i, current.Index (domain i))) := by
  intro first second equality
  cases first
  cases second
  cases equality
  rfl

/-- A function-request family is countable whenever the current names,
sorts, and appropriate function-symbol families are countable. -/
instance countable {current : WitnessIndexing M} {codomain : L.SortType}
    [Countable L.SortType]
    [∀ sort, Countable (current.Index sort)]
    [∀ (arity : ℕ) (domain : Context L arity),
      Countable (L.Function domain codomain)] :
    Countable (FunctionRequest current codomain) :=
  code_injective.countable

/-- The ambient value of a function request. -/
def value {current : WitnessIndexing M} {codomain : L.SortType}
    (request : FunctionRequest current codomain) : M.Carrier codomain :=
  M.functionInterpretation request.symbol
    (fun i ↦ current.point (request.domain i) (request.arguments i))

end FunctionRequest

/-- One approximate rational quantifier-witness request over a finite tuple
from the current stage. -/
structure QuantifierRequest (current : WitnessIndexing M)
    (sort : L.SortType) where
  arity : ℕ
  domain : Context L arity
  body : RationalFormula L (Context.cons sort domain)
  assignment : ∀ i, current.Index (domain i)
  precision : ℕ
  direction : ApproximationDirection

namespace QuantifierRequest

/-- A dependent code exposing the data of a quantifier request for
countability arguments. -/
def code {current : WitnessIndexing M} {sort : L.SortType}
    (request : QuantifierRequest current sort) :
    Σ arity : ℕ, Σ domain : Context L arity,
      RationalFormula L (Context.cons sort domain) ×
        ((∀ i, current.Index (domain i)) × ℕ × ApproximationDirection) :=
  ⟨request.arity, request.domain, request.body,
    request.assignment, request.precision, request.direction⟩

theorem code_injective {current : WitnessIndexing M} {sort : L.SortType} :
    Function.Injective
      (code : QuantifierRequest current sort →
        Σ arity : ℕ, Σ domain : Context L arity,
          RationalFormula L (Context.cons sort domain) ×
            ((∀ i, current.Index (domain i)) × ℕ × ApproximationDirection)) := by
  intro first second equality
  cases first
  cases second
  cases equality
  rfl

/-- A quantifier-request family is countable whenever the current names,
sorts, and rational syntax families are countable. -/
instance countable {current : WitnessIndexing M} {sort : L.SortType}
    [Countable L.SortType]
    [∀ nameSort, Countable (current.Index nameSort)]
    [∀ (arity : ℕ) (domain : Context L arity), Countable
      (RationalFormula L (Context.cons sort domain))] :
    Countable (QuantifierRequest current sort) :=
  code_injective.countable

/-- Interpret a request's finite assignment in the ambient structure. -/
def ambientAssignment {current : WitnessIndexing M} {sort : L.SortType}
    (request : QuantifierRequest current sort) : M.toPrestructure.Assignment request.domain :=
  fun i ↦ current.point (request.domain i) (request.assignment i)

/-- Choose the requested ambient near-witness. -/
def witness {current : WitnessIndexing M} {sort : L.SortType}
    (request : QuantifierRequest current sort) : M.Carrier sort :=
  match request.direction with
  | .supremum => Classical.choose <|
      exists_iSup_lt_add
        (fun value ↦ request.body.toFormula.realize M.toPrestructure
          (Fin.cons value request.ambientAssignment))
        (witnessError request.precision) (witnessError_pos request.precision)
  | .infimum => Classical.choose <|
      exists_lt_iInf_add
        (fun value ↦ request.body.toFormula.realize M.toPrestructure
          (Fin.cons value request.ambientAssignment))
        (witnessError request.precision) (witnessError_pos request.precision)

/-- The chosen point satisfies the requested approximation inequality. -/
theorem witness_spec {current : WitnessIndexing M} {sort : L.SortType}
    (request : QuantifierRequest current sort) :
    match request.direction with
    | .supremum =>
        (((Formula.iSup sort request.body.toFormula).realize M.toPrestructure
            request.ambientAssignment : ℝ) <
          (request.body.toFormula.realize M.toPrestructure
            (Fin.cons request.witness request.ambientAssignment) : ℝ) +
              witnessError request.precision)
    | .infimum =>
        ((request.body.toFormula.realize M.toPrestructure
            (Fin.cons request.witness request.ambientAssignment) : ℝ) <
          ((Formula.iInf sort request.body.toFormula).realize M.toPrestructure
            request.ambientAssignment : ℝ) + witnessError request.precision) := by
  cases hdirection : request.direction with
  | supremum =>
      simpa only [hdirection, witness, Formula.realize] using Classical.choose_spec
        (exists_iSup_lt_add
          (fun value ↦ request.body.toFormula.realize M.toPrestructure
            (Fin.cons value request.ambientAssignment))
          (witnessError request.precision) (witnessError_pos request.precision))
  | infimum =>
      simpa only [hdirection, witness, Formula.realize] using Classical.choose_spec
        (exists_lt_iInf_add
          (fun value ↦ request.body.toFormula.realize M.toPrestructure
            (Fin.cons value request.ambientAssignment))
          (witnessError request.precision) (witnessError_pos request.precision))

end QuantifierRequest

/-- Enlarge a stage by retaining its old points, closing once under every
function request, and adjoining every rational approximate witness request. -/
def next (current : WitnessIndexing M) : WitnessIndexing M where
  Index sort := current.Index sort ⊕
    (FunctionRequest current sort ⊕ QuantifierRequest current sort)
  indexNonempty sort :=
    ⟨Sum.inl (Classical.choice (current.indexNonempty sort))⟩
  point sort
    | .inl index => current.point sort index
    | .inr (.inl request) => request.value
    | .inr (.inr request) => request.witness

/-- Successor-stage names remain countable under countability of the
signature, rational syntax, and current names. -/
instance countable_next_index (current : WitnessIndexing M)
    [Countable L.SortType]
    [∀ sort, Countable (current.Index sort)]
    [∀ (arity : ℕ) (domain : Context L arity) (codomain : L.SortType),
      Countable (L.Function domain codomain)]
    [∀ (arity : ℕ) (domain : Context L arity),
      Countable (RationalFormula L domain)]
    (sort : L.SortType) : Countable (current.next.Index sort) := by
  change Countable (current.Index sort ⊕
    (FunctionRequest current sort ⊕ QuantifierRequest current sort))
  infer_instance

/-- The inclusion of old names in the successor stage. -/
def old (current : WitnessIndexing M) (sort : L.SortType) :
    current.Index sort → current.next.Index sort :=
  Sum.inl

@[simp]
theorem next_point_old (current : WitnessIndexing M) (sort : L.SortType)
    (index : current.Index sort) :
    current.next.point sort (current.old sort index) = current.point sort index :=
  rfl

/-- Iterate successor-stage enlargement through all finite stages. -/
def iterate (initial : WitnessIndexing M) : ℕ → WitnessIndexing M
  | 0 => initial
  | n + 1 => (iterate initial n).next

/-- Every finite witness stage has countable names under countability of
the initial names, signature, and rational syntax. -/
@[reducible] def countable_iterate_index (initial : WitnessIndexing M)
    [Countable L.SortType]
    [∀ sort, Countable (initial.Index sort)]
    [∀ (arity : ℕ) (domain : Context L arity) (codomain : L.SortType),
      Countable (L.Function domain codomain)]
    [∀ (arity : ℕ) (domain : Context L arity),
      Countable (RationalFormula L domain)] :
    ∀ (stage : ℕ) (sort : L.SortType),
      Countable ((initial.iterate stage).Index sort)
  | 0, sort => by
      change Countable (initial.Index sort)
      infer_instance
  | stage + 1, sort => by
      letI : ∀ nameSort, Countable ((initial.iterate stage).Index nameSort) :=
        initial.countable_iterate_index stage
      change Countable ((initial.iterate stage).next.Index sort)
      exact countable_next_index (initial.iterate stage) sort

@[simp]
theorem iterate_zero (initial : WitnessIndexing M) : initial.iterate 0 = initial :=
  rfl

@[simp]
theorem iterate_succ (initial : WitnessIndexing M) (n : ℕ) :
    initial.iterate (n + 1) = (initial.iterate n).next :=
  rfl

/-- Lift a name forward by a specified number of stages. -/
def liftBy (initial : WitnessIndexing M) (sort : L.SortType) (n : ℕ) :
    ∀ k : ℕ, (initial.iterate n).Index sort →
      (initial.iterate (n + k)).Index sort
  | 0, index => index
  | k + 1, index => (initial.iterate (n + k)).old sort
      (initial.liftBy sort n k index)

@[simp]
theorem point_liftBy (initial : WitnessIndexing M) (sort : L.SortType)
    (n k : ℕ) (index : (initial.iterate n).Index sort) :
    (initial.iterate (n + k)).point sort (initial.liftBy sort n k index) =
      (initial.iterate n).point sort index := by
  induction k with
  | zero => rfl
  | succ k induction =>
      calc
        (initial.iterate (n + (k + 1))).point sort
            (initial.liftBy sort n (k + 1) index) =
            (initial.iterate (n + k)).point sort
              (initial.liftBy sort n k index) := by
          simpa only [liftBy, Nat.add_assoc] using
            (initial.iterate (n + k)).next_point_old sort
              (initial.liftBy sort n k index)
        _ = _ := induction

/-- Lift a name to an arbitrary later stage. -/
def liftTo (initial : WitnessIndexing M) (sort : L.SortType)
    {n m : ℕ} (h : n ≤ m) (index : (initial.iterate n).Index sort) :
    (initial.iterate m).Index sort :=
  cast (congrArg (fun stage ↦ (initial.iterate stage).Index sort)
    (Nat.add_sub_of_le h))
    (initial.liftBy sort n (m - n) index)

theorem point_cast_stage (initial : WitnessIndexing M) (sort : L.SortType)
    {n m : ℕ} (e : n = m) (index : (initial.iterate n).Index sort) :
    (initial.iterate m).point sort
        (cast (congrArg (fun stage ↦ (initial.iterate stage).Index sort) e) index) =
      (initial.iterate n).point sort index := by
  subst m
  rfl

@[simp]
theorem point_liftTo (initial : WitnessIndexing M) (sort : L.SortType)
    {n m : ℕ} (h : n ≤ m) (index : (initial.iterate n).Index sort) :
    (initial.iterate m).point sort (initial.liftTo sort h index) =
      (initial.iterate n).point sort index := by
  unfold liftTo
  calc
    (initial.iterate m).point sort
        (cast (congrArg (fun stage ↦ (initial.iterate stage).Index sort)
          (Nat.add_sub_of_le h))
          (initial.liftBy sort n (m - n) index)) =
        (initial.iterate (n + (m - n))).point sort
          (initial.liftBy sort n (m - n) index) :=
      initial.point_cast_stage sort (Nat.add_sub_of_le h)
        (initial.liftBy sort n (m - n) index)
    _ = _ := initial.point_liftBy sort n (m - n) index

/-- Names in the omega-stage limit. -/
def LimitIndex (initial : WitnessIndexing M) (sort : L.SortType) :=
  Σ n : ℕ, (initial.iterate n).Index sort

/-- The omega-stage name family is countable under the same explicit
smallness assumptions. -/
@[reducible] def countable_limitIndex (initial : WitnessIndexing M)
    [Countable L.SortType]
    [∀ sort, Countable (initial.Index sort)]
    [∀ (arity : ℕ) (domain : Context L arity) (codomain : L.SortType),
      Countable (L.Function domain codomain)]
    [∀ (arity : ℕ) (domain : Context L arity),
      Countable (RationalFormula L domain)]
    (sort : L.SortType) : Countable (initial.LimitIndex sort) := by
  letI : ∀ stage nameSort,
      Countable ((initial.iterate stage).Index nameSort) :=
    initial.countable_iterate_index
  change Countable (Σ stage : ℕ, (initial.iterate stage).Index sort)
  infer_instance

/-- Interpret a limit name in the ambient structure. -/
def limitPoint (initial : WitnessIndexing M) (sort : L.SortType) :
    initial.LimitIndex sort → M.Carrier sort :=
  fun index ↦ (initial.iterate index.1).point sort index.2

/-- The largest stage occurring in a finite dependent assignment. -/
def commonStage (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity}
    (assignment : ∀ i, initial.LimitIndex (domain i)) : ℕ :=
  Finset.univ.sup fun i ↦ (assignment i).1

theorem stage_le_commonStage (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity}
    (assignment : ∀ i, initial.LimitIndex (domain i)) (i : Fin arity) :
    (assignment i).1 ≤ initial.commonStage assignment :=
  Finset.le_sup (f := fun j ↦ (assignment j).1) (Finset.mem_univ i)

/-- Lift a finite limit assignment into one common stage. -/
def assignmentAtCommonStage (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity}
    (assignment : ∀ i, initial.LimitIndex (domain i)) :
    ∀ i, (initial.iterate (initial.commonStage assignment)).Index (domain i) :=
  fun i ↦ initial.liftTo (domain i)
    (initial.stage_le_commonStage assignment i) (assignment i).2

@[simp]
theorem point_assignmentAtCommonStage (initial : WitnessIndexing M)
    {arity : ℕ} {domain : Context L arity}
    (assignment : ∀ i, initial.LimitIndex (domain i)) (i : Fin arity) :
    (initial.iterate (initial.commonStage assignment)).point (domain i)
        (initial.assignmentAtCommonStage assignment i) =
      initial.limitPoint (domain i) (assignment i) :=
  initial.point_liftTo (domain i) _ _

/-- The common-stage function request associated to a limit assignment. -/
def limitFunctionRequest (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity} {codomain : L.SortType}
    (symbol : L.Function domain codomain)
    (assignment : ∀ i, initial.LimitIndex (domain i)) :
    FunctionRequest (initial.iterate (initial.commonStage assignment)) codomain where
  arity := arity
  domain := domain
  symbol := symbol
  arguments := initial.assignmentAtCommonStage assignment

/-- The successor-stage limit name for a function value. -/
def limitFunctionIndex (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity} {codomain : L.SortType}
    (symbol : L.Function domain codomain)
    (assignment : ∀ i, initial.LimitIndex (domain i)) :
    initial.LimitIndex codomain :=
  ⟨initial.commonStage assignment + 1,
    Sum.inr (Sum.inl (initial.limitFunctionRequest symbol assignment))⟩

/-- Limit names are closed under every function interpretation. -/
theorem limitPoint_limitFunctionIndex (initial : WitnessIndexing M)
    {arity : ℕ} {domain : Context L arity} {codomain : L.SortType}
    (symbol : L.Function domain codomain)
    (assignment : ∀ i, initial.LimitIndex (domain i)) :
    initial.limitPoint codomain (initial.limitFunctionIndex symbol assignment) =
      M.functionInterpretation symbol
        (fun i ↦ initial.limitPoint (domain i) (assignment i)) := by
  change M.functionInterpretation symbol
      (fun i ↦ (initial.iterate (initial.commonStage assignment)).point
        (domain i) (initial.assignmentAtCommonStage assignment i)) = _
  apply congrArg (M.functionInterpretation symbol)
  funext i
  exact initial.point_assignmentAtCommonStage assignment i

/-- The common-stage quantifier request associated to a limit assignment. -/
def limitQuantifierRequest (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity} {sort : L.SortType}
    (body : RationalFormula L (Context.cons sort domain))
    (assignment : ∀ i, initial.LimitIndex (domain i))
    (precision : ℕ) (direction : ApproximationDirection) :
    QuantifierRequest (initial.iterate (initial.commonStage assignment)) sort where
  arity := arity
  domain := domain
  body := body
  assignment := initial.assignmentAtCommonStage assignment
  precision := precision
  direction := direction

/-- The successor-stage limit name selected by a quantifier request. -/
def limitWitness (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity} {sort : L.SortType}
    (body : RationalFormula L (Context.cons sort domain))
    (assignment : ∀ i, initial.LimitIndex (domain i))
    (precision : ℕ) (direction : ApproximationDirection) :
    initial.LimitIndex sort :=
  ⟨initial.commonStage assignment + 1,
    Sum.inr (Sum.inr
      (initial.limitQuantifierRequest body assignment precision direction))⟩

/-- Every rational quantifier request over a limit assignment has a verified
witness whose name belongs to the limit. -/
theorem limitWitness_spec (initial : WitnessIndexing M) {arity : ℕ}
    {domain : Context L arity} {sort : L.SortType}
    (body : RationalFormula L (Context.cons sort domain))
    (assignment : ∀ i, initial.LimitIndex (domain i))
    (precision : ℕ) (direction : ApproximationDirection) :
    match direction with
    | .supremum =>
        (((Formula.iSup sort body.toFormula).realize M.toPrestructure
            (fun i ↦ initial.limitPoint (domain i) (assignment i)) : ℝ) <
          (body.toFormula.realize M.toPrestructure
            (Fin.cons
              (initial.limitPoint sort
                (initial.limitWitness body assignment precision direction))
              (fun i ↦ initial.limitPoint (domain i) (assignment i))) : ℝ) +
            witnessError precision)
    | .infimum =>
        ((body.toFormula.realize M.toPrestructure
            (Fin.cons
              (initial.limitPoint sort
                (initial.limitWitness body assignment precision direction))
              (fun i ↦ initial.limitPoint (domain i) (assignment i))) : ℝ) <
          ((Formula.iInf sort body.toFormula).realize M.toPrestructure
            (fun i ↦ initial.limitPoint (domain i) (assignment i)) : ℝ) +
            witnessError precision) := by
  have hspec :=
    (initial.limitQuantifierRequest body assignment precision direction).witness_spec
  have hassignment :
      (initial.limitQuantifierRequest body assignment precision direction).ambientAssignment =
        (fun i ↦ initial.limitPoint (domain i) (assignment i)) := by
    funext i
    exact initial.point_assignmentAtCommonStage assignment i
  rw [hassignment] at hspec
  simpa [limitPoint, limitWitness, next, iterate] using hspec

/-- The substructure whose carriers are exactly the omega-stage limit
points.  Function requests make these ranges closed under every symbol. -/
def limitSubstructure (initial : WitnessIndexing M) : Substructure M.toPrestructure where
  carrier sort := Set.range (initial.limitPoint sort)
  carrier_nonempty := by
    intro sort
    let index : initial.LimitIndex sort :=
      ⟨0, by
        simpa only [iterate] using Classical.choice (initial.indexNonempty sort)⟩
    exact ⟨initial.limitPoint sort index, Set.mem_range_self index⟩
  function_mem := by
    intro arity domain codomain symbol arguments
    choose indices hindices using fun i ↦ (arguments i).property
    refine ⟨initial.limitFunctionIndex symbol indices, ?_⟩
    calc
      initial.limitPoint codomain (initial.limitFunctionIndex symbol indices) =
          M.functionInterpretation symbol
            (fun i ↦ initial.limitPoint (domain i) (indices i)) :=
        initial.limitPoint_limitFunctionIndex symbol indices
      _ = M.functionInterpretation symbol (fun i ↦ (arguments i : M.Carrier (domain i))) := by
        apply congrArg (M.functionInterpretation symbol)
        funext i
        exact hindices i

/-- Every initially named point belongs to the omega-stage substructure. -/
theorem initial_point_mem_limitSubstructure (initial : WitnessIndexing M)
    (sort : L.SortType) (index : initial.Index sort) :
    initial.point sort index ∈ initial.limitSubstructure.carrier sort := by
  refine ⟨⟨0, by simpa only [iterate] using index⟩, ?_⟩
  rfl

/-- The limit inclusion has rational approximate witnesses. -/
theorem limit_hasApproximateRationalQuantifierWitnesses
    (initial : WitnessIndexing M) :
    initial.limitSubstructure.inclusion.HasApproximateRationalQuantifierWitnesses := by
  intro arity domain sort body assignment ε hε
  choose indices hindices using fun i ↦ (assignment i).property
  obtain ⟨precision, hprecision⟩ := exists_nat_one_div_lt hε
  have herror : witnessError precision < ε := by
    simpa only [witnessError, Nat.cast_add, Nat.cast_one] using hprecision
  have hassignment :
      (fun i ↦ initial.limitPoint (domain i) (indices i)) =
        initial.limitSubstructure.inclusion.mapAssignment assignment := by
    funext i
    exact hindices i
  constructor
  · let witnessIndex := initial.limitWitness body indices precision .infimum
    refine ⟨⟨initial.limitPoint sort witnessIndex, Set.mem_range_self witnessIndex⟩, ?_⟩
    have hspec := initial.limitWitness_spec body indices precision .infimum
    simp only at hspec
    dsimp [witnessIndex]
    have hcons :
        (Fin.cons
          (initial.limitPoint sort
            (initial.limitWitness body indices precision .infimum))
          (fun i ↦ initial.limitPoint (domain i) (indices i)) :
            M.toPrestructure.Assignment (Context.cons sort domain)) =
        Fin.cons
          (initial.limitPoint sort
            (initial.limitWitness body indices precision .infimum))
          (initial.limitSubstructure.inclusion.mapAssignment assignment) :=
      congrArg (fun tail ↦ (Fin.cons
        (initial.limitPoint sort
          (initial.limitWitness body indices precision .infimum)) tail :
          M.toPrestructure.Assignment (Context.cons sort domain))) hassignment
    rw [← hcons, ← hassignment]
    exact lt_of_lt_of_le hspec (add_le_add_right herror.le _)
  · let witnessIndex := initial.limitWitness body indices precision .supremum
    refine ⟨⟨initial.limitPoint sort witnessIndex, Set.mem_range_self witnessIndex⟩, ?_⟩
    have hspec := initial.limitWitness_spec body indices precision .supremum
    simp only at hspec
    dsimp [witnessIndex]
    have hcons :
        (Fin.cons
          (initial.limitPoint sort
            (initial.limitWitness body indices precision .supremum))
          (fun i ↦ initial.limitPoint (domain i) (indices i)) :
            M.toPrestructure.Assignment (Context.cons sort domain)) =
        Fin.cons
          (initial.limitPoint sort
            (initial.limitWitness body indices precision .supremum))
          (initial.limitSubstructure.inclusion.mapAssignment assignment) :=
      congrArg (fun tail ↦ (Fin.cons
        (initial.limitPoint sort
          (initial.limitWitness body indices precision .supremum)) tail :
          M.toPrestructure.Assignment (Context.cons sort domain))) hassignment
    rw [← hcons, ← hassignment]
    exact lt_of_lt_of_le hspec (add_le_add_right herror.le _)

/-- The omega-stage witness hull is elementary in the ambient structure. -/
theorem limit_isElementary (initial : WitnessIndexing M) :
    initial.limitSubstructure.IsElementary :=
  initial.limitSubstructure.inclusion.isElementary_of_approximateQuantifierWitnesses <|
    initial.limitSubstructure.inclusion.hasApproximateQuantifierWitnesses_of_rational
      initial.limit_hasApproximateRationalQuantifierWitnesses

/-- The elementary inclusion of the omega-stage witness hull. -/
def limitElementaryEmbedding (initial : WitnessIndexing M) :
    ElementaryEmbedding initial.limitSubstructure.toPrestructure M.toPrestructure :=
  initial.limitSubstructure.elementaryEmbedding initial.limit_isElementary

/-- The closed ambient carrier generated by the omega-stage limit points. -/
def ClosedLimitCarrier (initial : WitnessIndexing M) (sort : L.SortType) :=
  closure (Set.range (initial.limitPoint sort))

/-- Regard a limit name as a point of its closed generated carrier. -/
def closedLimitPoint (initial : WitnessIndexing M) (sort : L.SortType)
    (index : initial.LimitIndex sort) : initial.ClosedLimitCarrier sort :=
  ⟨initial.limitPoint sort index, subset_closure (Set.mem_range_self index)⟩

/-- Limit names are dense in their closed generated carrier. -/
theorem denseRange_closedLimitPoint (initial : WitnessIndexing M)
    (sort : L.SortType) : DenseRange (initial.closedLimitPoint sort) := by
  intro point
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpoint := point.property
  change (point : M.Carrier sort) ∈
    closure (Set.range (initial.limitPoint sort)) at hpoint
  rw [Metric.mem_closure_iff] at hpoint
  obtain ⟨value, ⟨index, rfl⟩, hdist⟩ := hpoint ε hε
  exact ⟨initial.closedLimitPoint sort index, ⟨index, rfl⟩, hdist⟩

/-- The sortwise closures of the limit points form a substructure because the
dense family of limit points is already closed under every function symbol. -/
def closedLimitSubstructure (initial : WitnessIndexing M) :
    Substructure M.toPrestructure where
  carrier := initial.ClosedLimitCarrier
  carrier_nonempty := by
    intro sort
    let index : initial.LimitIndex sort :=
      ⟨0, by
        simpa only [iterate] using Classical.choice (initial.indexNonempty sort)⟩
    exact ⟨initial.limitPoint sort index,
      subset_closure (Set.mem_range_self index)⟩
  function_mem := by
    intro arity domain codomain symbol arguments
    let pointAssignment :
        (∀ i, initial.LimitIndex (domain i)) →
          ContinuousLogic.Assignment (fun sort ↦ initial.ClosedLimitCarrier sort) domain :=
      fun indices i ↦ initial.closedLimitPoint (domain i) (indices i)
    have hdense : DenseRange pointAssignment := by
      exact DenseRange.piMap fun i ↦ initial.denseRange_closedLimitPoint (domain i)
    let evaluate : ContinuousLogic.Assignment
        (fun sort ↦ initial.ClosedLimitCarrier sort) domain →
        M.Carrier codomain :=
      fun assignment ↦ M.functionInterpretation symbol
        (fun i ↦ (assignment i : M.Carrier (domain i)))
    have hcoe : Continuous
        (fun assignment : ContinuousLogic.Assignment
            (fun sort ↦ initial.ClosedLimitCarrier sort) domain ↦
          (fun i ↦ (assignment i : M.Carrier (domain i)) : M.toPrestructure.Assignment domain)) := by
      apply continuous_pi
      intro i
      exact continuous_subtype_val.comp (continuous_apply i)
    have hevaluate : Continuous evaluate :=
      (M.toPrestructure.function_controls symbol).uniformContinuous.continuous.comp hcoe
    have hmem : evaluate arguments ∈
        closure (evaluate '' Set.range pointAssignment) :=
      hevaluate.range_subset_closure_image_dense hdense ⟨arguments, rfl⟩
    refine closure_mono ?_ hmem
    rintro value ⟨_, ⟨indices, rfl⟩, rfl⟩
    refine ⟨initial.limitFunctionIndex symbol indices, ?_⟩
    exact initial.limitPoint_limitFunctionIndex symbol indices

/-- Inclusion of the raw omega-stage hull into its sortwise closure. -/
def limitToClosedEmbedding (initial : WitnessIndexing M) :
    Embedding initial.limitSubstructure.toPrestructure
      initial.closedLimitSubstructure.toPrestructure where
  toFun := fun _ value ↦ ⟨value, subset_closure value.property⟩
  isometry := fun _ ↦ isometry_subtype_coe
  map_function := by
    intro arity domain codomain symbol arguments
    apply Subtype.ext
    rfl
  map_predicate := by
    intro arity domain symbol arguments
    rfl

/-- The raw omega-stage hull is dense in its closed hull. -/
theorem denseRange_limitToClosedEmbedding (initial : WitnessIndexing M)
    (sort : L.SortType) :
    DenseRange (initial.limitToClosedEmbedding sort) := by
  intro point
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨index, hdist⟩ :=
    (initial.denseRange_closedLimitPoint sort).exists_dist_lt point hε
  let rawPoint : initial.limitSubstructure.toPrestructure.Carrier sort :=
    ⟨initial.limitPoint sort index, Set.mem_range_self index⟩
  exact ⟨initial.limitToClosedEmbedding sort rawPoint,
    ⟨rawPoint, rfl⟩, hdist⟩

/-- The dense embedding of the raw witness hull into its closure is
elementary. -/
def limitToClosedElementaryEmbedding (initial : WitnessIndexing M) :
    ElementaryEmbedding initial.limitSubstructure.toPrestructure
      initial.closedLimitSubstructure.toPrestructure where
  toEmbedding := initial.limitToClosedEmbedding
  map_formula := initial.limitToClosedEmbedding.isElementary_of_denseRange
    initial.denseRange_limitToClosedEmbedding

/-- A dense presentation of closed-hull assignments by raw-hull
assignments. -/
def closedLimitDensePresentation (initial : WitnessIndexing M) :
    DenseAssignmentPresentation initial.closedLimitSubstructure.toPrestructure where
  Index domain := initial.limitSubstructure.toPrestructure.Assignment domain
  point _ := initial.limitToClosedEmbedding.mapAssignment
  denseRange _ := DenseRange.piMap fun _ ↦
    initial.denseRange_limitToClosedEmbedding _

/-- The closed witness hull is elementary in the ambient structure. -/
theorem closedLimit_isElementary (initial : WitnessIndexing M) :
    initial.closedLimitSubstructure.IsElementary := by
  apply initial.closedLimitSubstructure.inclusion.isElementary_of_rationalFormula_eq_on_denseAssignments
    initial.closedLimitDensePresentation
  intro arity domain formula assignment
  calc
    formula.toFormula.realize initial.closedLimitSubstructure.toPrestructure
        (initial.limitToClosedEmbedding.mapAssignment assignment) =
        formula.toFormula.realize initial.limitSubstructure.toPrestructure assignment :=
      (initial.limitToClosedElementaryEmbedding.map_formula formula.toFormula assignment).symm
    _ = formula.toFormula.realize M.toPrestructure
        (initial.limitSubstructure.inclusion.mapAssignment assignment) :=
      initial.limitElementaryEmbedding.map_formula formula.toFormula assignment
    _ = formula.toFormula.realize M.toPrestructure
        (initial.closedLimitSubstructure.inclusion.mapAssignment
          (initial.limitToClosedEmbedding.mapAssignment assignment)) := by
      rfl

/-- The closed witness hull as a separated structure. -/
def closedLimitStructure (initial : WitnessIndexing M) : Structure L :=
  initial.closedLimitSubstructure.toStructure

/-- The elementary inclusion of the closed witness hull into the ambient
structure. -/
def closedLimitElementaryEmbedding (initial : WitnessIndexing M) :
    ElementaryEmbedding initial.closedLimitStructure.toPrestructure M.toPrestructure :=
  initial.closedLimitSubstructure.elementaryEmbedding initial.closedLimit_isElementary

/-- The closed hull is complete in every ambient complete sort. -/
@[reducible] def closedLimitCompleteSpace (initial : WitnessIndexing M)
    [∀ sort, CompleteSpace (M.Carrier sort)] (sort : L.SortType) :
    CompleteSpace (initial.closedLimitStructure.Carrier sort) :=
  isClosed_closure.isComplete.completeSpace_coe

/-- Countability of the limit names makes their closed carrier separable. -/
@[reducible] def closedLimitSeparableSpace (initial : WitnessIndexing M)
    (sort : L.SortType) [Countable (initial.LimitIndex sort)] :
    SeparableSpace (initial.closedLimitStructure.Carrier sort) :=
  ((Set.countable_range (initial.limitPoint sort)).isSeparable.closure).separableSpace

/-- Explicit countability assumptions on the signature, rational syntax,
and initial names make every closed-hull sort separable. -/
@[reducible] def closedLimitSeparableSpace_of_countable
    (initial : WitnessIndexing M)
    [Countable L.SortType]
    [∀ nameSort, Countable (initial.Index nameSort)]
    [∀ (arity : ℕ) (domain : Context L arity) (codomain : L.SortType),
      Countable (L.Function domain codomain)]
    [∀ (arity : ℕ) (domain : Context L arity),
      Countable (RationalFormula L domain)]
    (sort : L.SortType) :
    SeparableSpace (initial.closedLimitStructure.Carrier sort) := by
  letI : Countable (initial.LimitIndex sort) :=
    initial.countable_limitIndex sort
  exact initial.closedLimitSeparableSpace sort

/-- Countability of the total symbol families discharges all request and
rational-syntax countability premises. -/
@[reducible] def closedLimitSeparableSpace_of_countableSignature
    (initial : WitnessIndexing M)
    [Countable L.SortType]
    [Countable L.FunctionSymbol]
    [Countable L.PredicateSymbol]
    [∀ nameSort, Countable (initial.Index nameSort)]
    (sort : L.SortType) :
    SeparableSpace (initial.closedLimitStructure.Carrier sort) := by
  letI : ∀ (arity : ℕ) (domain : Context L arity)
      (codomain : L.SortType), Countable (L.Function domain codomain) :=
    fun _ _ _ ↦ L.countableFunctionOfTotal
  exact initial.closedLimitSeparableSpace_of_countable sort

/-- Every initially named point belongs to the closed elementary hull. -/
theorem initial_point_mem_closedLimitSubstructure (initial : WitnessIndexing M)
    (sort : L.SortType) (index : initial.Index sort) :
    initial.point sort index ∈ initial.closedLimitSubstructure.carrier sort :=
  subset_closure (initial.initial_point_mem_limitSubstructure sort index)

/-- The closed elementary hull generated by a sortwise family of named
parameters. -/
def parameterHull {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) : Structure L :=
  (ofParameters parameter).closedLimitStructure

/-- The canonical elementary embedding of a named-parameter hull into its
ambient structure. -/
def parameterHullElementaryEmbedding
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    ElementaryEmbedding (parameterHull parameter).toPrestructure M.toPrestructure :=
  (ofParameters parameter).closedLimitElementaryEmbedding

/-- A named parameter as an element of its closed elementary hull. -/
def parameterHullPoint {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    (sort : L.SortType) (name : Parameter sort) :
    (parameterHull parameter).Carrier sort :=
  ⟨parameter sort name,
    (ofParameters parameter).initial_point_mem_closedLimitSubstructure sort
      (Sum.inl name)⟩

/-- The hull embedding sends each named hull point to its original ambient
parameter. -/
@[simp]
theorem parameterHullElementaryEmbedding_point
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    (sort : L.SortType) (name : Parameter sort) :
    parameterHullElementaryEmbedding parameter sort
      (parameterHullPoint parameter sort name) = parameter sort name :=
  rfl

/-- Named-parameter hulls are complete inside sortwise complete ambient
structures. -/
@[reducible] def parameterHullCompleteSpace
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    [∀ sort, CompleteSpace (M.Carrier sort)] (sort : L.SortType) :
    CompleteSpace ((parameterHull parameter).Carrier sort) :=
  (ofParameters parameter).closedLimitCompleteSpace sort

/-- Countable named parameters in a countable signature generate a sortwise
separable closed elementary hull. -/
@[reducible] def parameterHullSeparableSpace
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    [Countable L.SortType]
    [Countable L.FunctionSymbol]
    [Countable L.PredicateSymbol]
    [∀ sort, Countable (Parameter sort)]
    (sort : L.SortType) :
    SeparableSpace ((parameterHull parameter).Carrier sort) := by
  letI : ∀ nameSort,
      Countable ((ofParameters parameter).Index nameSort) :=
    fun nameSort ↦ countable_ofParameters_index parameter nameSort
  exact (ofParameters parameter).closedLimitSeparableSpace_of_countableSignature sort

end WitnessIndexing

end

end ContinuousLogic
