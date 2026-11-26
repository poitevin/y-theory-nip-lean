import ContinuousLogic.Elementary.ParameterExtension
import ContinuousLogic.Elementary.Universe
import ContinuousLogic.Los
import Mathlib.Topology.Ultrafilter

/-! A direct elementary-diagram construction of an embedding into an ultrapower. -/

namespace YTheoryNIP.ElementaryUltrapower

open ContinuousLogic Filter Set
open scoped Topology

noncomputable section

universe u v

variable {L : Signature.{0, 0, 0}} (M : Prestructure.{0, 0, 0, u} L)
  (N : Prestructure.{0, 0, 0, v} L)

/-- A choice of a target value for every sorted source element. -/
abbrev Naming := ∀ s, M.Carrier s → N.Carrier s

private structure Test where
  arity : ℕ
  domain : Context L arity
  formula : Formula L domain
  names : M.Assignment domain

variable {M} in
private def Test.value (t : Test M) (p : Naming M N) : TruthValue :=
  t.formula.realize N (fun i => p (t.domain i) (t.names i))

private theorem finite_approximation_same_universe (N : Prestructure.{0, 0, 0, u} L)
    (h : ElementarilyEquivalent M N)
    {m : ℕ} (tests : Fin m → Test M) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Naming M N, ∀ i,
      dist ((tests i).value N p) ((tests i).value M (fun _ x => x)) < ε := by
  classical
  let Name := Σ s, M.Carrier s
  let name (i : Fin m) (j : Fin (tests i).arity) : Name :=
    ⟨(tests i).domain j, (tests i).names j⟩
  let support : Finset Name :=
    Finset.univ.image (fun p : Σ i : Fin m, Fin (tests i).arity => name p.1 p.2)
  have hmem (i : Fin m) (j : Fin (tests i).arity) : name i j ∈ support :=
    Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
  let e := (Fintype.equivFin {a // a ∈ support}).symm
  let Γ : Context L (Fintype.card {a // a ∈ support}) := fun i => (e i).val.1
  let index (s : L.SortType) (x : M.Carrier s) (hx : (⟨s, x⟩ : Name) ∈ support) :=
    e.symm ⟨⟨s, x⟩, hx⟩
  have sortEq (s : L.SortType) (x : M.Carrier s) (hx : (⟨s, x⟩ : Name) ∈ support) :
      Γ (index s x hx) = s :=
    congrArg (fun p : {a // a ∈ support} => p.val.1) (e.apply_symm_apply ⟨⟨s, x⟩, hx⟩)
  let variableAt (s : L.SortType) (x : M.Carrier s) (hx : (⟨s, x⟩ : Name) ∈ support) :
      Context.Variable Γ s :=
    sortEq s x hx ▸ Context.Variable.ofIndex (index s x hx)
  let subst (i : Fin m) : Term.Substitution (tests i).domain Γ :=
    fun {_} v => match v with
    | .ofIndex j => .variable (variableAt _ _ (hmem i j))
  let assign (P : Prestructure.{0, 0, 0, u} L) (a : P.Assignment Γ) : Naming M P :=
    fun s x => if hx : (⟨s, x⟩ : Name) ∈ support then
      sortEq s x hx ▸ a (index s x hx)
    else Classical.choice (P.carrierNonempty s)
  have hsubst (P : Prestructure.{0, 0, 0, u} L) (a : P.Assignment Γ) (i : Fin m) :
      ((tests i).formula.substitute (subst i)).realize P a = (tests i).value P (assign P a) := by
    rw [Formula.realize_substitute, Test.value]
    congr 1
    funext j
    change (Term.variable (variableAt _ _ (hmem i j))).realize P a = _
    rw [Term.realize_variable]
    unfold variableAt
    rw [Context.Variable.lookup_castSort]
    have hm : (⟨(tests i).domain j, (tests i).names j⟩ : Name) ∈ support := hmem i j
    simp only [assign, dif_pos hm, Context.Variable.lookup]
  let a₀ : M.Assignment Γ := fun i => (e i).val.2
  have h₀ (s : L.SortType) (x : M.Carrier s) (hx : (⟨s, x⟩ : Name) ∈ support) :
      assign M a₀ s x = x := by
    simp only [assign, dif_pos hx, a₀]
    have he : (e (e.symm ⟨⟨s, x⟩, hx⟩)).val = (⟨s, x⟩ : Name) :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have transport {a b : Name} (h : a = b) : (congrArg Sigma.fst h ▸ a.2) = b.2 := by
      cases h
      rfl
    exact transport he
  let combination : Formula L Γ :=
    .connective (Connective.finiteSup m) fun i =>
      .connective (Connective.distanceFrom ((tests i).value M (fun _ x => x)))
        (fun _ => (tests i).formula.substitute (subst i))
  have heval (P : Prestructure.{0, 0, 0, u} L) (a : P.Assignment Γ) :
      combination.realize P a = Finset.univ.sup (fun i =>
        TruthValue.metricDistance ((tests i).value P (assign P a))
          ((tests i).value M (fun _ x => x))) := by
    simp only [combination, Formula.realize, Connective.finiteSup_apply,
      Connective.distanceFrom_apply, hsubst]
  have hz : combination.realize M a₀ = trueValue := by
    rw [heval]
    apply le_antisymm _ bot_le
    apply Finset.sup_le
    intro i _
    have hv : (tests i).value M (assign M a₀) = (tests i).value M (fun _ x => x) := by
      unfold Test.value
      congr 1
      funext j
      exact h₀ _ _ (hmem i j)
    rw [hv]
    apply le_of_eq
    change _ = trueValue
    exact Subtype.ext (by rw [TruthValue.metricDistance_coe, dist_self, trueValue_coe])
  have hq : (combination.iInfAll Γ).sentenceValue M = trueValue :=
    le_antisymm ((Formula.iInfAll_sentenceValue_le Γ combination M a₀).trans_eq hz) bot_le
  obtain ⟨a, ha⟩ := Formula.exists_realize_lt_iInfAll_add Γ combination N ε hε
  rw [← h _, hq, trueValue_coe, zero_add, heval] at ha
  refine ⟨assign N a, fun i => ?_⟩
  have hi := Finset.le_sup
    (f := fun i => TruthValue.metricDistance ((tests i).value N (assign N a))
      ((tests i).value M (fun _ x => x))) (Finset.mem_univ i)
  rw [← TruthValue.metricDistance_coe]
  exact lt_of_le_of_lt hi ha

private theorem finite_approximation (h : ElementarilyEquivalent M N)
    {m : ℕ} (tests : Fin m → Test M) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Naming M N, ∀ i,
      dist ((tests i).value N p) ((tests i).value M (fun _ x => x)) < ε := by
  let M' := Prestructure.universeLift.{0, 0, 0, u, v} M
  let N' := Prestructure.universeLift.{0, 0, 0, v, u} N
  let eM := Prestructure.universeLiftElementaryEmbedding.{0, 0, 0, u, v} M
  let eN := Prestructure.universeLiftElementaryEmbedding.{0, 0, 0, v, u} N
  let lifted (i : Fin m) : Test M' :=
    ⟨(tests i).arity, (tests i).domain, (tests i).formula, eM.toEmbedding.mapAssignment (tests i).names⟩
  have h' : ElementarilyEquivalent M' N' := fun sentence =>
    (eM.sentenceValue_eq sentence).symm.trans ((h sentence).trans (eN.sentenceValue_eq sentence))
  obtain ⟨p', hp'⟩ := finite_approximation_same_universe M' N' h' lifted ε hε
  let p (s : L.SortType) (x : M.Carrier s) : N.Carrier s := (p' s ⟨x⟩).down
  have ht (i) : (tests i).value N p = (lifted i).value N' p' :=
    eN.map_formula (tests i).formula (fun j => p _ ((tests i).names j))
  have hs (i) : (tests i).value M (fun _ x => x) = (lifted i).value M' (fun _ x => x) :=
    eM.map_formula (tests i).formula (tests i).names
  exact ⟨p, fun i => by rw [ht, hs]; exact hp' i⟩

private def profile (p : Naming M N) : Test M → TruthValue := fun t => t.value N p
private def sourceProfile : Test M → TruthValue := profile M M (fun _ x => x)

private theorem profile_mem_closure (h : ElementarilyEquivalent M N) :
    sourceProfile M ∈ closure (range (profile M N)) := by
  classical
  apply mem_closure_iff.2
  intro S hS hm
  obtain ⟨tests, neighborhoods, hh, hs⟩ := isOpen_pi_iff.mp hS _ hm
  by_cases ht : tests.Nonempty
  · have hb (t : Test M) (ht' : t ∈ tests) :
        ∃ ε > 0, Metric.ball (sourceProfile M t) ε ⊆ neighborhoods t :=
      Metric.isOpen_iff.mp (hh t ht').1 _ (hh t ht').2
    let ε (t : Test M) := if ht' : t ∈ tests then Classical.choose (hb t ht') else 1
    let δ := tests.inf' ht ε
    have hδ : 0 < δ :=
      Finset.inf'_mem (Ioi (0 : ℝ)) (by
        intro a ha b hb
        change 0 < a at ha
        change 0 < b at hb
        exact lt_min ha hb) tests ht ε
        (fun t ht' => by simpa [ε, ht'] using (Classical.choose_spec (hb t ht')).1)
    let e := (Fintype.equivFin {t // t ∈ tests}).symm
    obtain ⟨p, hp⟩ := finite_approximation M N h (fun i => (e i).val) δ hδ
    refine ⟨profile M N p, hs ?_, mem_range_self p⟩
    rw [Set.mem_pi]
    intro t ht'
    have hdist := hp (e.symm ⟨t, ht'⟩)
    rw [e.apply_symm_apply] at hdist
    apply (Classical.choose_spec (hb t ht')).2
    apply Metric.mem_ball.mpr
    exact hdist.trans_le ((Finset.inf'_le ε ht').trans_eq (dif_pos ht'))
  · let p : Naming M N := fun s _ => Classical.choice (N.carrierNonempty s)
    refine ⟨profile M N p, hs ?_, mem_range_self p⟩
    rw [Set.mem_pi]
    intro t ht'
    exact (ht ⟨t, ht'⟩).elim

/-- Elementary equivalence supplies an elementary embedding into a completed
ultrapower. The index set consists of choices of values for the typed names. -/
theorem exists_elementaryEmbedding (A : Structure.{0, 0, 0, u} L) (B : Structure.{0, 0, 0, v} L)
    (h : ElementarilyEquivalent A.toPrestructure B.toPrestructure) :
    ∃ U : Ultrafilter (Naming A.toPrestructure B.toPrestructure),
      Nonempty (ElementaryEmbedding A.toPrestructure
        (ReducedProduct.completedReducedProduct U (fun _ => B.toPrestructure)).toPrestructure) := by
  let M := A.toPrestructure
  let N := B.toPrestructure
  have hc := profile_mem_closure M N h
  letI : (comap (profile M N) (𝓝 (sourceProfile M))).NeBot :=
    comap_neBot_iff.mpr fun t ht => by
      obtain ⟨_, hz, p, rfl⟩ := mem_closure_iff_nhds.mp hc t ht
      exact ⟨p, hz⟩
  let U := Ultrafilter.of (comap (profile M N) (𝓝 (sourceProfile M)))
  have hu : Tendsto (profile M N) (U : Filter (Naming M N)) (𝓝 (sourceProfile M)) :=
    tendsto_iff_comap.mpr (Ultrafilter.of_le _)
  let P := ReducedProduct.completedReducedProduct U (fun _ => N)
  let f (s : L.SortType) (x : M.Carrier s) : P.Carrier s :=
    (ReducedProduct.rawPrestructure U (fun _ => N)).toCompletedCarrier s (fun p => p s x)
  refine ⟨U, ⟨elementaryEmbeddingOfParameterSameType A P f ?_⟩⟩
  intro arity domain formula names
  let t : Test M := ⟨arity, domain, formula, names⟩
  change sourceProfile M t = formula.realize P.toPrestructure (fun i => f (domain i) (names i))
  rw [show (fun i => f (domain i) (names i)) =
    (ReducedProduct.rawPrestructure U (fun _ => N)).completionEmbedding.mapAssignment
      (fun i p => p (domain i) (names i)) from rfl,
    ReducedProduct.formula_realize_completed]
  symm
  apply Ultralimit.eq_of_tendsto
  exact (continuous_apply t).continuousAt.tendsto.comp hu

end
end YTheoryNIP.ElementaryUltrapower
