import YTheoryNIP.PrimeOrbits
import ContinuousLogic.Types.CompactTypeRealizations
import ContinuousLogic.Types.DefinableMaps
import ContinuousLogic.Types.AlgebraicElementaryExtension

/-! Algebraic and definable closure in the rational Banach-ball sorts. -/

namespace YTheoryNIP.PrimeClosure

open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula PrimeOrbits PrimeModel
open scoped NNReal Cardinal

noncomputable section

universe u

variable {M : Type u} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A singleton parameter is named at its specified rational-ball sort. -/
def oneParameter {r : ℚ≥0} (a : RationalNormBall M r) (s : ℚ≥0) :
    Set (RationalNormBall M s) :=
  {x | (⟨s,x⟩ : Σ t, RationalNormBall M t) = ⟨r,a⟩}

omit [NormedSpace ℝ M] in
theorem oneParameter_mem {r : ℚ≥0} (a : RationalNormBall M r) : a ∈ oneParameter a r :=
  rfl

private theorem oneParameter_image (e : PrimeEmbedding M) {r : ℚ≥0}
    (a : RationalNormBall PrimeSpace r) :
    ElementaryEmbedding.parameterImage (M := structureOf PrimeSpace) (N := structureOf M) e
      (oneParameter a) = oneParameter (e r a) := by
  funext s
  ext x
  change (∃ y, y ∈ oneParameter a s ∧ e s y = x) ↔ x ∈ oneParameter (e r a) s
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact congrArg (fun z : Σ t, RationalNormBall PrimeSpace t =>
      (⟨z.1,e z.1 z.2⟩ : Σ t, RationalNormBall M t)) hy
  · intro hx
    have h : (⟨s,x⟩ : Σ t, RationalNormBall M t) = ⟨r,e r a⟩ := hx
    obtain rfl : s = r := congrArg Sigma.fst h
    exact ⟨a,rfl,(sigma_mk_injective h).symm⟩

private theorem empty_small {κ : Cardinal.{u}} (hκ : ℵ₁ ≤ κ) :
    #(Σ s, LiftedSubsetNames (structureOf M) (fun _ => ∅) s) < κ := by
  let T := Σ s, LiftedSubsetNames (structureOf M) (fun _ => ∅) s
  letI : IsEmpty T := ⟨fun x => x.2.down.property⟩
  exact (Cardinal.mk_le_aleph0 (α := T)).trans_lt (Cardinal.aleph0_lt_aleph_one.trans_le hκ)

private theorem oneParameter_small {κ : Cardinal.{u}} (hκ : ℵ₁ ≤ κ)
    {r : ℚ≥0} (a : RationalNormBall M r) :
    #(Σ s, LiftedSubsetNames (structureOf M) (oneParameter a) s) < κ := by
  let T := Σ s, LiftedSubsetNames (structureOf M) (oneParameter a) s
  let val (x : T) : Σ t, RationalNormBall M t := ⟨x.1,x.2.down.val⟩
  have hi : Function.Injective val := by
    rintro ⟨s,⟨⟨x,hx⟩⟩⟩ ⟨t,⟨⟨y,hy⟩⟩⟩ h
    obtain rfl : s = t := congrArg Sigma.fst h
    obtain rfl : x = y := sigma_mk_injective h
    rfl
  letI : Subsingleton T := ⟨fun x y => hi
    (x.2.down.property.trans y.2.down.property.symm)⟩
  exact (Cardinal.mk_le_aleph0 (α := T)).trans_lt (Cardinal.aleph0_lt_aleph_one.trans_le hκ)

private theorem eq_zero_of_neg_eq {x : M} (h : -x = x) : x = 0 := by
  have ht : (2 : ℝ) • x = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

variable [CompleteSpace M]

/-- The algebraic closure of any parameters transported from the prime
model remains inside its image, on every rational sort. -/
theorem algebraic_subset_range (e : PrimeEmbedding M)
    (A : ∀ r, Set (RationalNormBall PrimeSpace r)) (s : ℚ≥0) :
    algebraicClosure (structureOf M)
      (ElementaryEmbedding.parameterImage (M := structureOf PrimeSpace) (N := structureOf M) e A) s ⊆
        Set.range (e s) := by
  letI : CompleteSpace ((structureOf PrimeSpace).Carrier s) :=
    (isClosed_le (continuous_norm (E := PrimeSpace)) (continuous_const (y := (s : ℝ)))).completeSpace_coe
  letI : CompleteSpace ((structureOf M).Carrier s) :=
    (isClosed_le (continuous_norm (E := M)) (continuous_const (y := (s : ℝ)))).completeSpace_coe
  rw [← ElementaryEmbedding.parameterImage_algebraicClosure
    (M := structureOf PrimeSpace) (N := structureOf M) e A s]
  exact Set.image_subset_range _ _

variable {κ : Cardinal.{u}} (hs : IsSaturated (Balls M) κ)
    (hh : IsStronglyHomogeneous (structureOf M) κ) (hκ : ℵ₁ ≤ κ)

include hs hh hκ in
/-- The empty-set algebraic closure is the prime image. -/
theorem acl_empty (e : PrimeEmbedding M) (s : ℚ≥0) :
    algebraicClosure (structureOf M) (fun _ => ∅) s = Set.range (e s) := by
  apply Set.Subset.antisymm
  · have h := algebraic_subset_range e (fun _ => ∅) s
    have he : ElementaryEmbedding.parameterImage (M := structureOf PrimeSpace)
        (N := structureOf M) e (fun _ => ∅) = (fun _ => ∅) :=
      funext fun r => Set.image_empty (e r)
    exact (congrArg (fun A => algebraicClosure (structureOf M) A s ⊆ Set.range (e s)) he).mp h
  · rintro _ ⟨x,rfl⟩
    apply (mem_algebraicClosure_iff_isCompact_automorphismOrbit
      hs hh hκ (fun _ => ∅) (point := e s x) (empty_small (M := M) hκ)).mpr
    rw [prime_orbit e s x]
    exact (Set.finite_insert.mpr (Set.finite_singleton _)).isCompact

omit [CompleteSpace M] in
/-- Zero, named in every sort, is the empty-set definable closure. -/
theorem dcl_empty (s : ℚ≥0) :
    definableClosure (structureOf M) (fun _ => ∅) s =
      {rationalBallZero (E := M) s} := by
  ext x
  constructor
  · intro hx
    have h := Isomorphism.fixed_of_mem_definableClosure (M := structureOf M) negation
      (by simp [ContinuousLogic.Isomorphism.Fixes]) hx
    exact Subtype.ext (eq_zero_of_neg_eq (congrArg Subtype.val h))
  · intro hx
    have he : x = rationalBallZero (E := M) s := hx
    subst x
    let zero : Term language (Context.empty language) s :=
      .func (.zero s) (fun i => i.elim0)
    exact zero.realize_mem_definableClosure (structureOf M) (fun _ => ∅)
      (fun i => i.elim0) (fun i => i.elim0)

include hs hh hκ in
/-- Naming one nonzero point of the prime image defines the whole image. -/
theorem dcl_point (e : PrimeEmbedding M) {r : ℚ≥0} (a : RationalNormBall PrimeSpace r)
    (ha : (e r a).val ≠ 0) (s : ℚ≥0) :
    definableClosure (structureOf M) (oneParameter (e r a)) s = Set.range (e s) := by
  apply Set.Subset.antisymm
  · have h := algebraic_subset_range e (oneParameter a) s
    rw [oneParameter_image] at h
    exact (definableClosure_subset_algebraicClosure _ _ _).trans h
  · rw [definableClosure_eq_automorphismFixedPoints hs hh
      (Cardinal.aleph0_lt_aleph_one.le.trans hκ) (oneParameter (e r a)) s
      (oneParameter_small hκ _)]
    rintro _ ⟨x,rfl⟩
    apply mem_automorphismFixedPoints_iff.mpr
    intro σ hfix
    obtain ⟨ε,hε⟩ := automorphism_on_prime e σ
    have he := hε r a
    rw [hfix r (e r a) (oneParameter_mem (e r a))] at he
    rcases ε.property with h | h
    · apply Subtype.ext
      rw [hε s x, h, one_smul]
    · rw [h,neg_one_smul] at he
      exact (ha (eq_zero_of_neg_eq he.symm)).elim

include hs hh hκ in
theorem acl_point (e : PrimeEmbedding M) {r : ℚ≥0} (a : RationalNormBall PrimeSpace r)
    (ha : (e r a).val ≠ 0) (s : ℚ≥0) :
    algebraicClosure (structureOf M) (oneParameter (e r a)) s = Set.range (e s) := by
  apply Set.Subset.antisymm
  · have h := algebraic_subset_range e (oneParameter a) s
    rwa [oneParameter_image] at h
  · rw [← dcl_point hs hh hκ e a ha s]
    exact definableClosure_subset_algebraicClosure _ _ _

include hs hh hκ in
/-- Corollary `cor:algebraic-closure`, with an ambient singleton at any
rational radius and all conclusions stated sort by sort. -/
theorem cor_algebraic_closure (e : PrimeEmbedding M) :
    (∀ s, algebraicClosure (structureOf M) (fun _ => ∅) s = Set.range (e s)) ∧
    (∀ s, definableClosure (structureOf M) (fun _ => ∅) s = {rationalBallZero (E := M) s}) ∧
    ∀ (r : ℚ≥0) (a : RationalNormBall M r), a ∈ Set.range (e r) → a.val ≠ 0 →
      ∀ s, definableClosure (structureOf M) (oneParameter a) s = Set.range (e s) ∧
        algebraicClosure (structureOf M) (oneParameter a) s = Set.range (e s) := by
  refine ⟨acl_empty hs hh hκ e, dcl_empty, ?_⟩
  rintro r _ ⟨a,rfl⟩ ha s
  exact ⟨dcl_point hs hh hκ e a ha s, acl_point hs hh hκ e a ha s⟩

end
end YTheoryNIP.PrimeClosure
