import YTheoryNIP.AuxiliaryAxisPower
import YTheoryNIP.OrderPowerTypes
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Countable order matches suffice for the Hilbert-and-index orbit argument. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples Filter OrderPowerTypes OmittedColumnPower
open scoped NNReal RealInnerProductSpace Cardinal

noncomputable section

universe u

private theorem matching_perm {I : Type u} [LT I] (hI : ¬ Countable I)
    {R : Set (I × I)} (hc : R.Countable) (hm : Matches R) :
    ∃ σ : I ≃ I, ∀ p ∈ R, σ p.1 = p.2 := by
  classical
  let s := Prod.fst '' R
  have mem (x : s) : ∃ y, (x.val,y) ∈ R := by
    obtain ⟨⟨_,y⟩,h,he⟩ := x.property
    exact ⟨y,he ▸ h⟩
  let f : s ↪ I := ⟨fun x => Classical.choose (mem x),fun x y he => by
    apply Subtype.ext
    have hx : (Classical.choose (mem x),x.val) ∈ Prod.swap ⁻¹' R :=
      Classical.choose_spec (mem x)
    have hy : (Classical.choose (mem y),y.val) ∈ Prod.swap ⁻¹' R :=
      Classical.choose_spec (mem y)
    change Classical.choose (mem x) = Classical.choose (mem y) at he
    rw [← he] at hy
    exact hm.swap.singleValued hx hy⟩
  letI : Uncountable I := ⟨hI⟩
  have hs : Cardinal.mk ↥s < Cardinal.mk I :=
    (Cardinal.le_aleph0_iff_set_countable.mpr (hc.image _)).trans_lt Cardinal.aleph0_lt_mk
  obtain ⟨σ,hσ⟩ := Cardinal.extend_function_of_lt f hs ⟨Equiv.refl I⟩
  refine ⟨σ,fun p hp => ?_⟩
  let x : s := ⟨p.1,⟨p,hp,rfl⟩⟩
  exact (hσ x).trans (hm.singleValued (Classical.choose_spec (mem x)) hp)

variable {I H : Type u} [LinearOrder I] [Nonempty I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def mapSort (σ : I ≃ I) (W : H ≃ₗᵢ[ℝ] H) :
    (r : AuxSort) → Carrier I H r → Carrier I H r
  | none, i => σ i
  | some _, x => ⟨W x.val, (W.norm_map _).trans_le x.property⟩

private def Covers (A : Axes I H) (D : Set I) :
    (r : AuxSort) → Carrier I H r → Prop
  | none, i => i ∈ D
  | some _, x => indexSupport A (fun _ : Fin 1 => x.val) ⊆ D

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem covers_mono (A : Axes I H) {D T : Set I} (h : D ⊆ T) {r : AuxSort}
    {x : Carrier I H r} (hx : Covers A D r x) : Covers A T r x := by
  cases r
  · exact h hx
  · exact hx.trans h

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem covers_map (A : Axes I H) (σ : I ≃ I) (W : H ≃ₗᵢ[ℝ] H)
    (hE : ∀ i, W (A.E i).val = (A.E (σ i)).val)
    (hF : ∀ i, W (A.F i).val = (A.F (σ i)).val)
    (D : Set I) {r : AuxSort} {x : Carrier I H r} (hx : Covers A D r x) :
    Covers A (σ '' D) r (mapSort σ W r x) := by
  cases r with
  | none => exact ⟨x,hx,rfl⟩
  | some r =>
    intro i hi
    obtain ⟨j,rfl⟩ := σ.surjective i
    refine ⟨j,hx ?_,rfl⟩
    obtain ⟨k,hk⟩ := hi
    refine ⟨k,?_⟩
    change ⟪(A.E (σ j)).val,W x.val⟫ ≠ 0 ∨ ⟪(A.F (σ j)).val,W x.val⟫ ≠ 0 at hk
    rwa [← hE,← hF,W.inner_map_map,W.inner_map_map] at hk

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem mapSort_symm (σ : I ≃ I) (W : H ≃ₗᵢ[ℝ] H) (s : AuxSort) (x : Carrier I H s) :
    mapSort σ.symm W.symm s (mapSort σ W s x) = x := by
  cases s
  · exact σ.symm_apply_apply x
  · exact Subtype.ext (W.symm_apply_apply x.val)

omit [CompleteSpace H] in
private theorem term_map (A : Axes I H) (σ : I ≃ I) (W : H ≃ₗᵢ[ℝ] H)
    (hE : ∀ i, W (A.E i).val = (A.E (σ i)).val)
    (hF : ∀ i, W (A.F i).val = (A.F (σ i)).val)
    {n : ℕ} {Γ : Context language n} (a : (standard A).Assignment Γ) :
    ∀ {r : language.SortType} (t : Term language Γ r),
    t.realize (standard A).toPrestructure (fun i => mapSort σ W (Γ i) (a i)) =
      mapSort σ W r (t.realize (standard A).toPrestructure a)
  | _, .variable (.ofIndex _) => rfl
  | _, .func f ts => by
    simp only [Term.realize, fun i => term_map A σ W hE hF a (ts i)]
    cases f with
    | hilbert f =>
      apply Subtype.ext
      cases f with
      | inclusion _ => rfl
      | zero _ => exact W.map_zero.symm
      | neg _ => exact (W.map_neg _).symm
      | add _ _ => exact (W.map_add _ _).symm
      | smul c _ => exact (W.map_smul (c : ℝ) _).symm
    | row => exact Subtype.ext (hE _).symm
    | col => exact Subtype.ext (hF _).symm
termination_by structural _ t => t

omit [CompleteSpace H] in
private theorem index_term_covered (A : Axes I H) {D : Set I} {n : ℕ}
    {Γ : Context language n} (a : (standard A).Assignment Γ)
    (ha : ∀ i, Covers A D (Γ i) (a i)) :
    ∀ {r : language.SortType} (t : Term language Γ r), r = none →
      Covers A D r (t.realize (standard A).toPrestructure a)
  | _, .variable (.ofIndex i), _ => ha i
  | _, .func f _, hr => by cases f <;> cases hr

omit [CompleteSpace H] in
private theorem mapSort_dist (A : Axes I H) (σ : I ≃ I) (W : H ≃ₗᵢ[ℝ] H)
    (s : AuxSort) (x y : (standard A).toPrestructure.Carrier s) :
    dist (mapSort σ W s x : (standard A).toPrestructure.Carrier s)
      (mapSort σ W s y) = dist x y := by
  cases s with
  | none =>
    classical
    have h₁ := standard_index_dist A (mapSort σ W none x) (mapSort σ W none y)
    have h₂ := standard_index_dist A x y
    refine (h₁.trans ?_).trans h₂.symm
    simp only [mapSort]
    have he : σ (x : I) = σ y ↔ (x : I) = (y : I) := σ.injective.eq_iff
    split_ifs <;> tauto
  | some r => exact W.isometry.dist_eq x.val y.val

/-- Finite assignments related by a countable elementary match of the named
indices and a Hilbert isometry extending the matched action on the axes. -/
private structure OrbitPosition (A : Axes I H) {n : ℕ} {Γ : Context language n}
    (a b : (standard A).Assignment Γ) where
  pairs : Set (I × I)
  countable : pairs.Countable
  order : Matches pairs
  labels : I ≃ I
  relabel : ∀ p ∈ pairs, labels p.1 = p.2
  hilbert : H ≃ₗᵢ[ℝ] H
  row : ∀ i, hilbert (A.E i).val = (A.E (labels i)).val
  col : ∀ i, hilbert (A.F i).val = (A.F (labels i)).val
  cover : ∀ i, Covers A (Prod.fst '' pairs) (Γ i) (a i)
  assignment : ∀ i, mapSort labels hilbert (Γ i) (a i) = b i

omit [CompleteSpace H] in
private theorem OrbitPosition.lt_iff {A : Axes I H} {n : ℕ} {Γ : Context language n}
    {a b : (standard A).Assignment Γ} (p : OrbitPosition A a b)
    {x y : I} (hx : x ∈ Prod.fst '' p.pairs) (hy : y ∈ Prod.fst '' p.pairs) :
    x < y ↔ p.labels x < p.labels y := by
  obtain ⟨⟨x,z⟩,hx,rfl⟩ := hx
  obtain ⟨⟨y,w⟩,hy,rfl⟩ := hy
  have h := p.order 2 ![(x,z),(y,w)] (by intro i; fin_cases i <;> assumption)
  rw [show p.labels x = z from p.relabel (x,z) hx, show p.labels y = w from p.relabel (y,w) hy]
  exact h.lt_iff 0 1

private def OrbitPosition.symm {A : Axes I H} {n : ℕ} {Γ : Context language n}
    {a b : (standard A).Assignment Γ} (p : OrbitPosition A a b) : OrbitPosition A b a where
  pairs := Prod.swap ⁻¹' p.pairs
  countable := p.countable.preimage Prod.swap_injective
  order := p.order.swap
  labels := p.labels.symm
  relabel := fun q hq => p.labels.symm_apply_eq.mpr (p.relabel q.swap hq).symm
  hilbert := p.hilbert.symm
  row := fun i => by
    apply p.hilbert.injective
    rw [p.hilbert.apply_symm_apply,p.row,p.labels.apply_symm_apply]
  col := fun i => by
    apply p.hilbert.injective
    rw [p.hilbert.apply_symm_apply,p.col,p.labels.apply_symm_apply]
  cover := fun i => by
    rw [← p.assignment i]
    apply covers_mono A _ (covers_map A p.labels p.hilbert p.row p.col _ (p.cover i))
    rintro _ ⟨_,⟨⟨j,k⟩,hq,rfl⟩,rfl⟩
    rw [show p.labels j = k from p.relabel (j,k) hq]
    exact ⟨(k,j),hq,rfl⟩
  assignment := fun i => by rw [← p.assignment i, mapSort_symm]

omit [CompleteSpace H] in
private theorem OrbitPosition.distance {A : Axes I H} {n : ℕ} {Γ : Context language n}
    {a b : (standard A).Assignment Γ} (p : OrbitPosition A a b)
    {r : AuxSort} (l t : Term language Γ r) :
    (Formula.distance l t).realize (standard A).toPrestructure a =
      (Formula.distance l t).realize (standard A).toPrestructure b := by
  have ha : (fun i => mapSort p.labels p.hilbert (Γ i) (a i)) = b := funext p.assignment
  have hl := term_map A p.labels p.hilbert p.row p.col a l
  have ht := term_map A p.labels p.hilbert p.row p.col a t
  rw [ha] at hl ht
  simp only [Formula.realize,hl,ht]
  apply (normalizedDistance_eq_iff_nndist_eq _ _ _ _ _ _ _).mpr
  apply NNReal.eq
  simp only [coe_nndist]
  have hd := mapSort_dist A p.labels p.hilbert r
    (l.realize (standard A).toPrestructure a) (t.realize (standard A).toPrestructure a)
  exact hd.symm

omit [CompleteSpace H] in
private theorem OrbitPosition.predicate {A : Axes I H} {n : ℕ} {Γ : Context language n}
    {a b : (standard A).Assignment Γ} (p : OrbitPosition A a b)
    {k : ℕ} {Δ : Context language k} (s : language.Predicate Δ)
    (t : (i : Fin k) → Term language Γ (Δ i)) :
    (Formula.predicate s t).realize (standard A).toPrestructure a =
      (Formula.predicate s t).realize (standard A).toPrestructure b := by
  cases s
  have ha : (fun i => mapSort p.labels p.hilbert (Γ i) (a i)) = b := funext p.assignment
  have ht (i : Fin 2) := term_map A p.labels p.hilbert p.row p.col a (t i)
  simp only [ha] at ht
  simp only [Formula.realize,standard_lt,ht,mapSort]
  have h := p.lt_iff (index_term_covered A a p.cover (t 0) rfl)
    (index_term_covered A a p.cover (t 1) rfl)
  split_ifs <;> tauto

private def sortVector : (r : AuxSort) → Carrier I H r → H
  | none, _ => 0
  | some _, x => x.val

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem sortVector_map (σ : I ≃ I) (W : H ≃ₗᵢ[ℝ] H)
    (s : AuxSort) (x : Carrier I H s) :
    sortVector s (mapSort σ W s x) = W (sortVector s x) := by
  cases s
  · exact W.map_zero.symm
  · rfl

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem sortVector_support (A : Axes I H) {D : Set I} {s : AuxSort}
    {x : Carrier I H s} (h : Covers A D s x) :
    indexSupport A (fun _ : Fin 1 => sortVector s x) ⊆ D := by
  cases s with
  | none => simp [sortVector,indexSupport]
  | some _ => exact h

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem axis_mem_support (A : Axes I H) (x : H) {i : I ⊕ I}
    (h : ⟪axisFamily A i,x⟫ ≠ 0) :
    i.elim id id ∈ indexSupport A (fun _ : Fin 1 => x) := by
  cases i with
  | inl j => exact ⟨0,Or.inl h⟩
  | inr j => exact ⟨0,Or.inr h⟩

private theorem OrbitPosition.extend_labels {A : Axes I H} (hA : Orthonormal ℝ (axisFamily A))
    {n : ℕ} {Γ : Context language n} {a b : (standard A).Assignment Γ}
    (p : OrbitPosition A a b) {T : Set (I × I)} (hc : T.Countable) (hm : Matches T)
    (hle : p.pairs ⊆ T) (σ : I ≃ I) (hσ : ∀ q ∈ T, σ q.1 = q.2) :
    ∃ p' : OrbitPosition A a b, p'.pairs = T := by
  let x := fun i => sortVector (Γ i) (a i)
  let y := fun i => sortVector (Γ i) (b i)
  have hw (i : Fin n) : p.hilbert (x i) = y i := by
    change p.hilbert (sortVector (Γ i) (a i)) = sortVector (Γ i) (b i)
    rw [← p.assignment i,sortVector_map]
  have hg (i j : Fin n) : ⟪x i,x j⟫ = ⟪y i,y j⟫ := by
    rw [← hw i,← hw j,p.hilbert.inner_map_map]
  have agree {i : I} (hi : i ∈ Prod.fst '' p.pairs) : p.labels i = σ i := by
    obtain ⟨q,hq,rfl⟩ := hi
    exact (p.relabel q hq).trans (hσ q (hle hq)).symm
  let e := Equiv.sumCongr p.labels p.labels
  let e' := Equiv.sumCongr σ σ
  have agree_axis {i : I ⊕ I} (hi : i.elim id id ∈ Prod.fst '' p.pairs) :
      e i = e' i := by
    cases i with
    | inl i => exact congrArg Sum.inl (agree hi)
    | inr i => exact congrArg Sum.inr (agree hi)
  have haxis (i : I ⊕ I) : p.hilbert (axisFamily A i) = axisFamily A (e i) := by
    cases i with
    | inl i => exact p.row i
    | inr i => exact p.col i
  have coeff (r : Fin n) (i : I ⊕ I) :
      ⟪axisFamily A i,x r⟫ = ⟪axisFamily A (e' i),y r⟫ := by
    let j := e.symm (e' i)
    have hj : e j = e' i := e.apply_symm_apply _
    have he : ⟪axisFamily A (e' i),y r⟫ = ⟪axisFamily A j,x r⟫ := by
      rw [← hw r,← hj,← haxis,p.hilbert.inner_map_map]
    rw [he]
    have hs {k : I ⊕ I} (hk : ⟪axisFamily A k,x r⟫ ≠ 0) : e k = e' k :=
      agree_axis (sortVector_support A (p.cover r) (axis_mem_support A (x r) hk))
    by_cases hi : ⟪axisFamily A i,x r⟫ = 0
    · by_cases hj0 : ⟪axisFamily A j,x r⟫ = 0
      · exact hi.trans hj0.symm
      · have hji : j = i := e'.injective ((hs hj0).symm.trans hj)
        exact False.elim (hj0 (hji.symm ▸ hi))
    · exact congrArg (fun k => ⟪axisFamily A k,x r⟫)
        (e.injective ((hs hi).trans hj.symm))
  obtain ⟨W,hW,hE,hF⟩ := exists_hilbert_permutation A hA σ x y coeff hg
  refine ⟨⟨T,hc,hm,σ,hσ,W,hE,hF,
    fun i => covers_mono A (Set.image_mono hle) (p.cover i), fun i => ?_⟩,rfl⟩
  have map_eq (s : AuxSort) (u v : Carrier I H s)
      (hu : Covers A (Prod.fst '' p.pairs) s u)
      (hp : mapSort p.labels p.hilbert s u = v)
      (hw : W (sortVector s u) = sortVector s v) : mapSort σ W s u = v := by
    cases s with
    | none => exact (agree hu).symm.trans hp
    | some _ => exact Subtype.ext hw
  exact map_eq (Γ i) _ _ (p.cover i) (p.assignment i) (hW i)

private def sortSupport (A : Axes I H) : (s : AuxSort) → Carrier I H s → Set I
  | none, i => {i}
  | some _, x => indexSupport A (fun _ : Fin 1 => x.val)

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem sortSupport_countable (A : Axes I H)
    (hA : Orthonormal ℝ (axisFamily A)) (s : AuxSort) (x : Carrier I H s) :
    (sortSupport A s x).Countable := by
  cases s
  · exact Set.countable_singleton _
  · exact indexSupport_countable A hA _

omit [LinearOrder I] [Nonempty I] [CompleteSpace H] in
private theorem covers_of_sortSupport (A : Axes I H) {D : Set I}
    (s : AuxSort) (x : Carrier I H s) (h : sortSupport A s x ⊆ D) : Covers A D s x := by
  cases s
  · exact h rfl
  · exact h

section Power

variable {S H' : Type u} [LinearOrder S] [Nonempty S] [Infinite S]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  (U : Ultrafilter ℕ)

local notation "G" => GermOf U S

local instance : Nonempty G := ⟨(Germ.ofFun fun _ => Classical.choice ‹Nonempty S›)⟩

private def extendAssignment {A : Axes G H'} {n : ℕ} {Γ : Context language n} (s : AuxSort)
    (x : (standard A).toPrestructure.Carrier s) (a : (standard A).Assignment Γ) :
    (standard A).Assignment (Context.cons s Γ) :=
  Fin.cons x a

private theorem OrbitPosition.forth (hU : (U : Filter ℕ) ≤ atTop)
    {A : Axes G H'} (hA : Orthonormal ℝ (axisFamily A))
    {n : ℕ} {Γ : Context language n} {a b : (standard A).Assignment Γ}
    (p : OrbitPosition A a b) (s : AuxSort) (x : (standard A).toPrestructure.Carrier s) :
    ∃ y : (standard A).toPrestructure.Carrier s,
      Nonempty (OrbitPosition A (extendAssignment U s x a) (extendAssignment U s y b)) := by
  obtain ⟨T,hc,hm,hp,hx⟩ := p.order.extend_countable U hU p.countable _
    (sortSupport_countable A hA s x)
  obtain ⟨σ,hσ⟩ := matching_perm (germ_uncountable U hU) hc hm
  obtain ⟨q,hq⟩ := p.extend_labels hA hc hm hp σ hσ
  refine ⟨mapSort q.labels q.hilbert s x,⟨⟨q.pairs,q.countable,q.order,q.labels,
    q.relabel,q.hilbert,q.row,q.col,?_,?_⟩⟩⟩
  · intro i
    refine Fin.cases ?_ (fun j => q.cover j) i
    exact covers_of_sortSupport A s x (hq ▸ hx)
  · intro i
    exact Fin.cases rfl (fun j => q.assignment j) i

private theorem formulas_eq_of_position (hU : (U : Filter ℕ) ≤ atTop)
    {A : Axes G H'} (hA : Orthonormal ℝ (axisFamily A))
    {n : ℕ} {Γ : Context language n} (φ : Formula language Γ)
    (a b : (standard A).Assignment Γ) (p : OrbitPosition A a b) :
    φ.realize (standard A).toPrestructure a = φ.realize (standard A).toPrestructure b := by
  induction φ with
  | distance l t => exact p.distance l t
  | predicate s t => exact p.predicate s t
  | constant _ => rfl
  | connective gate children ih =>
    simp only [Formula.realize]
    congr 1
    funext i
    exact ih i _ _ p
  | iSup r body ih =>
    simp only [Formula.realize]
    apply le_antisymm <;> apply iSup_le
    · intro x
      obtain ⟨y,⟨q⟩⟩ := p.forth U hU hA r x
      have he := ih _ _ q
      exact he.le.trans (le_iSup (fun z => body.realize (standard A).toPrestructure (Fin.cons z b)) y)
    · intro y
      obtain ⟨x,⟨q⟩⟩ := p.symm.forth U hU hA r y
      have he := ih _ _ q
      exact he.le.trans (le_iSup (fun z => body.realize (standard A).toPrestructure (Fin.cons z a)) x)
  | iInf r body ih =>
    simp only [Formula.realize]
    apply le_antisymm <;> apply le_iInf
    · intro y
      obtain ⟨x,⟨q⟩⟩ := p.symm.forth U hU hA r y
      exact (iInf_le _ x).trans (ih _ _ q).ge
    · intro x
      obtain ⟨y,⟨q⟩⟩ := p.forth U hU hA r x
      exact (iInf_le _ y).trans (ih _ _ q).ge

/-- A countable match of index labels and equality of the coefficient and
Gram data imply equality of all auxiliary formulas in the standard power. -/
theorem formula_eq_of_countable_match_in_power (hU : (U : Filter ℕ) ≤ atTop)
    (A : Axes G H') (hA : Orthonormal ℝ (axisFamily A))
    {n : ℕ} (Γ : Fin n → ℚ≥0) (a b : (standard A).Assignment (HContext Γ))
    (R : Set (G × G)) (hc : R.Countable) (hm : Matches R)
    (ha : indexSupport A (fun i => (a i : RationalNormBall H' (Γ i)).val) ⊆ Prod.fst '' R)
    (hb : indexSupport A (fun i => (b i : RationalNormBall H' (Γ i)).val) ⊆ Prod.snd '' R)
    (hE : ∀ r p, p ∈ R → ⟪(A.E p.1).val,(a r : RationalNormBall H' (Γ r)).val⟫ =
      ⟪(A.E p.2).val,(b r : RationalNormBall H' (Γ r)).val⟫)
    (hF : ∀ r p, p ∈ R → ⟪(A.F p.1).val,(a r : RationalNormBall H' (Γ r)).val⟫ =
      ⟪(A.F p.2).val,(b r : RationalNormBall H' (Γ r)).val⟫)
    (hgram : ∀ r s, ⟪(a r : RationalNormBall H' (Γ r)).val,(a s : RationalNormBall H' (Γ s)).val⟫ =
      ⟪(b r : RationalNormBall H' (Γ r)).val,(b s : RationalNormBall H' (Γ s)).val⟫)
    (φ : Formula language (HContext Γ)) :
    φ.realize (standard A).toPrestructure a = φ.realize (standard A).toPrestructure b := by
  obtain ⟨σ,hσ⟩ := matching_perm (germ_uncountable U hU) hc hm
  let x (i : Fin n) := (a i : RationalNormBall H' (Γ i)).val
  let y (i : Fin n) := (b i : RationalNormBall H' (Γ i)).val
  have right (i : G) (hi : σ i ∈ Prod.snd '' R) : i ∈ Prod.fst '' R := by
    obtain ⟨p,hp,he⟩ := hi
    exact ⟨p,hp,σ.injective ((hσ p hp).trans he)⟩
  have coef (v : G → RationalNormBall H' 1)
      (hv : ∀ r p, p ∈ R → ⟪(v p.1).val,x r⟫ = ⟪(v p.2).val,y r⟫)
      (hs : ∀ r i, ⟪(v i).val,x r⟫ ≠ 0 → i ∈ indexSupport A x)
      (ht : ∀ r i, ⟪(v i).val,y r⟫ ≠ 0 → i ∈ indexSupport A y)
      (r : Fin n) (i : G) :
      ⟪(v i).val,x r⟫ = ⟪(v (σ i)).val,y r⟫ := by
    classical
    by_cases hi : i ∈ Prod.fst '' R
    · obtain ⟨p,hp,rfl⟩ := hi
      rw [hσ p hp]
      exact hv r p hp
    · have h₁ : ⟪(v i).val,x r⟫ = 0 := not_not.mp fun hn => hi (ha (hs r i hn))
      have h₂ : ⟪(v (σ i)).val,y r⟫ = 0 := not_not.mp fun hn => hi (right i (hb (ht r (σ i) hn)))
      exact h₁.trans h₂.symm
  have hcoeff (r : Fin n) (i : G ⊕ G) :
      ⟪axisFamily A i,x r⟫ = ⟪axisFamily A (Equiv.sumCongr σ σ i),y r⟫ := by
    cases i with
    | inl i => exact coef A.E hE (fun r _ h => ⟨r,Or.inl h⟩) (fun r _ h => ⟨r,Or.inl h⟩) r i
    | inr i => exact coef A.F hF (fun r _ h => ⟨r,Or.inr h⟩) (fun r _ h => ⟨r,Or.inr h⟩) r i
  obtain ⟨W,hW,hrow,hcol⟩ := exists_hilbert_permutation A hA σ x y hcoeff hgram
  apply formulas_eq_of_position U hU hA
  refine ⟨R,hc,hm,σ,hσ,W,hrow,hcol,?_,fun r => Subtype.ext (hW r)⟩
  intro r i hi
  obtain ⟨_,he | hf⟩ := hi
  · exact ha ⟨r,Or.inl he⟩
  · exact ha ⟨r,Or.inr hf⟩

end Power

/-- The graph of a bijection on supported order indices. -/
def supportGraph {I : Type u} {s t : Set I} (f : s ≃ t) : Set (I × I) :=
  Set.range (fun i : s => (i.val,(f i).val))

/-- The manuscript's hypotheses on the support bijection and the Hilbert tuples. -/
structure SupportMatch {n : ℕ} (A : Axes I H) (a b : Fin n → H)
    (f : indexSupport A a ≃ indexSupport A b) : Prop where
  elementary : Matches (supportGraph f)
  row : ∀ r i, ⟪(A.E i.val).val,a r⟫ = ⟪(A.E (f i).val).val,b r⟫
  col : ∀ r i, ⟪(A.F i.val).val,a r⟫ = ⟪(A.F (f i).val).val,b r⟫
  gram : ∀ r s, ⟪a r,a s⟫ = ⟪b r,b s⟫

section Standard

open NormFormula NormFormula.BanachUltrapower

variable [Infinite I]

omit [CompleteSpace H] in
/-- For a standard presentation, the partial elementary support bijection
alone suffices for equality of every auxiliary formula value. The proof
uses exact back-and-forth over countably many named axes in a single power. -/
theorem formula_eq_of_partial_elementary_match
    (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A)) {n : ℕ} (Γ : Fin n → ℚ≥0)
    (a b : (standard A).Assignment (HContext Γ))
    (f : indexSupport A (fun r => (a r : RationalNormBall H (Γ r)).val) ≃
      indexSupport A (fun r => (b r : RationalNormBall H (Γ r)).val))
    (m : SupportMatch A (fun r => (a r : RationalNormBall H (Γ r)).val)
      (fun r => (b r : RationalNormBall H (Γ r)).val) f)
    (φ : Formula language (HContext Γ)) :
    φ.realize (standard A).toPrestructure a = φ.realize (standard A).toPrestructure b := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let E := axisDiagonalElementary U A
  let A' := powerAxes U A
  let x (r : Fin n) := (a r : RationalNormBall H (Γ r)).val
  let y (r : Fin n) := (b r : RationalNormBall H (Γ r)).val
  let a' := E.toEmbedding.mapAssignment a
  let b' := E.toEmbedding.mapAssignment b
  let g (p : I × I) := (diagonalIndex U p.1,diagonalIndex U p.2)
  let R := g '' supportGraph f
  have hc : R.Countable := by
    letI : Countable (indexSupport A x) := (indexSupport_countable A hA x).to_subtype
    exact (Set.countable_range _).image g
  have hm : Matches R := m.elementary.diagonal U
  have map_val (c : (standard A).Assignment (HContext Γ)) :
      (fun r => (E.toEmbedding.mapAssignment c r :
        RationalNormBall (BanachUltrapower U H) (Γ r)).val) =
        (fun r => UltrapowerMaps.diagonal U (c r : RationalNormBall H (Γ r)).val) :=
    funext fun r => axisDiagonalElementary_ball U A (Γ r) (c r)
  have hsa : indexSupport A' (fun r => (a' r : RationalNormBall (BanachUltrapower U H) (Γ r)).val) ⊆
      Prod.fst '' R := by
    change indexSupport A' (fun r => (E.toEmbedding.mapAssignment a r :
      RationalNormBall (BanachUltrapower U H) (Γ r)).val) ⊆ _
    rw [map_val a,indexSupport_diagonal U A hA x]
    rintro _ ⟨i,hi,rfl⟩
    let p := (i,(f ⟨i,hi⟩).val)
    exact ⟨g p,⟨p,⟨⟨i,hi⟩,rfl⟩,rfl⟩,rfl⟩
  have hsb : indexSupport A' (fun r => (b' r : RationalNormBall (BanachUltrapower U H) (Γ r)).val) ⊆
      Prod.snd '' R := by
    change indexSupport A' (fun r => (E.toEmbedding.mapAssignment b r :
      RationalNormBall (BanachUltrapower U H) (Γ r)).val) ⊆ _
    rw [map_val b,indexSupport_diagonal U A hA y]
    rintro _ ⟨j,hj,rfl⟩
    let i := f.symm ⟨j,hj⟩
    let p := (i.val,(f i).val)
    exact ⟨g p,⟨p,⟨i,rfl⟩,rfl⟩,congrArg (fun z : indexSupport A y => diagonalIndex U z.val)
      (f.apply_symm_apply ⟨j,hj⟩)⟩
  have hE (r : Fin n) (p : GermOf U I × GermOf U I) (hp : p ∈ R) :
      ⟪(A'.E p.1).val,(a' r : RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫ =
      ⟪(A'.E p.2).val,(b' r : RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫ := by
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hp
    change ⟪(A'.E (diagonalIndex U i.val)).val,(E.toEmbedding.mapAssignment a r :
      RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫ =
      ⟪(A'.E (diagonalIndex U (f i).val)).val,(E.toEmbedding.mapAssignment b r :
      RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫
    rw [congrFun (map_val a) r,congrFun (map_val b) r]
    exact (power_coefficient_diagonal U A (x r) (.inl i.val)).trans
      ((m.row r i).trans (power_coefficient_diagonal U A (y r) (.inl (f i).val)).symm)
  have hF (r : Fin n) (p : GermOf U I × GermOf U I) (hp : p ∈ R) :
      ⟪(A'.F p.1).val,(a' r : RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫ =
      ⟪(A'.F p.2).val,(b' r : RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫ := by
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hp
    change ⟪(A'.F (diagonalIndex U i.val)).val,(E.toEmbedding.mapAssignment a r :
      RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫ =
      ⟪(A'.F (diagonalIndex U (f i).val)).val,(E.toEmbedding.mapAssignment b r :
      RationalNormBall (BanachUltrapower U H) (Γ r)).val⟫
    rw [congrFun (map_val a) r,congrFun (map_val b) r]
    exact (power_coefficient_diagonal U A (x r) (.inr i.val)).trans
      ((m.col r i).trans (power_coefficient_diagonal U A (y r) (.inr (f i).val)).symm)
  have hd (c : (standard A).Assignment (HContext Γ)) (r s : Fin n) :
      ⟪(E.toEmbedding.mapAssignment c r : RationalNormBall (BanachUltrapower U H) (Γ r)).val,
        (E.toEmbedding.mapAssignment c s : RationalNormBall (BanachUltrapower U H) (Γ s)).val⟫ =
      ⟪(c r : RationalNormBall H (Γ r)).val,(c s : RationalNormBall H (Γ s)).val⟫ := by
    rw [congrFun (map_val c) r,congrFun (map_val c) s]
    let D : H →ₗᵢ[ℝ] BanachUltrapower U H := UltrapowerMaps.diagonalIsometry U
    exact D.inner_map_map _ _
  have hp := formula_eq_of_countable_match_in_power U hU A' (powerAxes_orthonormal U A hA)
    Γ a' b' R hc hm hsa hsb hE hF (fun r s => (hd a r s).trans ((m.gram r s).trans (hd b r s).symm)) φ
  exact (E.isElementary φ a).trans (hp.trans (E.isElementary φ b).symm)

omit [CompleteSpace H] in
/-- Equality of all pure rational Banach-ball formula values under the same
support and Gram hypotheses, for the Banach structure interpreted in a
standard presentation. -/
theorem banach_formula_eq_of_partial_elementary_match
    (A : Axes I H) (hA : Orthonormal ℝ (axisFamily A)) {n : ℕ} (Γ : Fin n → ℚ≥0)
    (a b : (banachStructure A).Assignment Γ)
    (f : indexSupport A (fun r => (a r : RationalNormBall (Interpreted A) (Γ r)).val.val) ≃
      indexSupport A (fun r => (b r : RationalNormBall (Interpreted A) (Γ r)).val.val))
    (m : SupportMatch A (fun r => (a r : RationalNormBall (Interpreted A) (Γ r)).val.val)
      (fun r => (b r : RationalNormBall (Interpreted A) (Γ r)).val.val) f)
    (φ : Formula banachLanguage Γ) :
    φ.realize (banachStructure A).toPrestructure a =
      φ.realize (banachStructure A).toPrestructure b := by
  apply Subtype.ext
  change (φ.realize (banachStructure A).toPrestructure a : ℝ) =
    (φ.realize (banachStructure A).toPrestructure b : ℝ)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨ψ,hψ⟩ := formula_approximation φ (show 0 < ε / 2 by positivity)
  let P : StandardPresentation := ⟨I,H,A⟩
  have ha := hψ P a
  have hb := hψ P b
  have hab := formula_eq_of_partial_elementary_match A hA Γ
    (banachAssignment A a) (banachAssignment A b) f m ψ
  change |(φ.realize (banachStructure A).toPrestructure a : ℝ) -
    (ψ.realize (standard A).toPrestructure (banachAssignment A a) : ℝ)| < ε / 2 at ha
  change |(φ.realize (banachStructure A).toPrestructure b : ℝ) -
    (ψ.realize (standard A).toPrestructure (banachAssignment A b) : ℝ)| < ε / 2 at hb
  rw [hab] at ha
  calc
    _ ≤ |(φ.realize (banachStructure A).toPrestructure a : ℝ) -
          (ψ.realize (standard A).toPrestructure (banachAssignment A b) : ℝ)| +
        |(ψ.realize (standard A).toPrestructure (banachAssignment A b) : ℝ) -
          (φ.realize (banachStructure A).toPrestructure b : ℝ)| := abs_sub_le _ _ _
    _ ≤ ε := by
      rw [abs_sub_comm _ (φ.realize _ b : ℝ)]
      linarith

end Standard

end
end YTheoryNIP.AuxiliaryLanguage
