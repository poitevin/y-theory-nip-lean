import YTheoryNIP.DiscreteOrderTheory
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype

/-! Initial and successive truncated gaps of finite subsets of the naturals. -/

namespace YTheoryNIP.TruncatedGaps

open DiscreteOrderTheory

variable {S T : Finset ℕ}

/-- The increasing bijection in the manuscript identifies the initial and
successive gaps after truncation. The two finite sets already have the same
cardinality because the bijection is an order isomorphism. -/
structure Match (L : ℕ) (f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ)) : Prop where
  initial : ∀ a : ↥(↑S : Set ℕ), (∀ b : ↥(↑S : Set ℕ), a ≤ b) → min (a : ℕ) L = min (f a : ℕ) L
  successive : ∀ a b : ↥(↑S : Set ℕ), a < b → (∀ c : ↥(↑S : Set ℕ), a < c → c < b → False) →
    min ((b : ℕ) - (a : ℕ) - 1) L = min ((f b : ℕ) - (f a : ℕ) - 1) L

private theorem min_add_of_min_eq (L a a' b b' c : ℕ)
    (ha : min a L = min a' L) (hb : min b L = min b' L) :
    min (a + b + c) L = min (a' + b' + c) L := by
  omega

/-- Matching successive gaps also matches the truncated interior length
between any two named points. -/
theorem Match.between {L : ℕ} {f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ)}
    (h : Match L f) (a b : ↥(↑S : Set ℕ)) (hab : a < b) :
    min ((b : ℕ) - (a : ℕ) - 1) L = min ((f b : ℕ) - (f a : ℕ) - 1) L := by
  generalize hn : (b : ℕ) - (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hex : ∃ c, a < c ∧ c < b
    · obtain ⟨c,hac,hcb⟩ := hex
      have hac' : (a : ℕ) < c := hac
      have hcb' : (c : ℕ) < b := hcb
      have hfac : (f a : ℕ) < f c := f.strictMono hac
      have hfcb : (f c : ℕ) < f b := f.strictMono hcb
      have ha := ih ((c : ℕ) - (a : ℕ)) (by omega) a c hac rfl
      have hb := ih ((b : ℕ) - (c : ℕ)) (by omega) c b hcb rfl
      have he := min_add_of_min_eq L _ _ _ _ 1 ha hb
      convert he using 2 <;> omega
    · simpa only [hn] using h.successive a b hab (fun c hac hcb => hex ⟨c,hac,hcb⟩)

/-- Matching the initial gap also matches the truncated distance from zero
to every named point. -/
theorem Match.before {L : ℕ} {f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ)}
    (h : Match L f) (a : ↥(↑S : Set ℕ)) :
    min (a : ℕ) L = min (f a : ℕ) L := by
  generalize hn : (a : ℕ) = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hex : ∃ b, b < a
    · obtain ⟨b,hba⟩ := hex
      have hb : (b : ℕ) < a := hba
      have hfb : (f b : ℕ) < f a := f.strictMono hba
      have he := min_add_of_min_eq L _ _ _ _ 1
        (ih (b : ℕ) (by omega) b rfl) (h.between b a hba)
      convert he using 2 <;> omega
    · simpa only [hn] using h.initial a (fun b => le_of_not_gt (fun hb => hex ⟨b,hb⟩))

/-- The gap data restrict along any two paired suborders. This formulation
allows repetitions in later uses by first restricting to the range. -/
theorem Match.restrict {S' T' : Finset ℕ} {L : ℕ}
    {f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ)} (h : Match L f)
    (g : ↥(↑S' : Set ℕ) ≃o ↥(↑T' : Set ℕ))
    (incl : S' ⊆ S)
    (comm : ∀ a : ↥(↑S' : Set ℕ),
      (g a : ℕ) = (f ⟨a.val,incl a.property⟩ : ℕ)) : Match L g where
  initial a _ := by rw [comm]; exact h.before ⟨a.val,incl a.property⟩
  successive a b hab _ := by
    rw [comm, comm]
    exact h.between ⟨a.val,incl a.property⟩ ⟨b.val,incl b.property⟩ hab

private theorem succIterate_nat (k n : ℕ) : Order.succ^[k] n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- The truncated gaps control all successor-offset comparisons up to the cutoff.
This comparison includes the least point and works for enumerations with repeats. -/
theorem Match.orderMatch {L m : ℕ} {f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ)}
    (h : Match L f) (hL : 0 < L) (s : Fin m → ↥(↑S : Set ℕ)) :
    DiscreteOrderTheory.Match L (fun i => (s i : ℕ)) (fun i => (f (s i) : ℕ)) := by
  intro i j k hk
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change Order.succ^[k] (0 : ℕ) ≤ (s j : ℕ) ↔
        Order.succ^[k] (0 : ℕ) ≤ (f (s j) : ℕ)
      simp only [succIterate_nat, zero_add]
      have he := h.before (s j)
      omega
  | some i =>
    cases j with
    | none =>
      change Order.succ^[k] (s i : ℕ) ≤ 0 ↔ Order.succ^[k] (f (s i) : ℕ) ≤ 0
      rw [succIterate_nat, succIterate_nat]
      have he := h.before (s i)
      omega
    | some j =>
      change Order.succ^[k] (s i : ℕ) ≤ (s j : ℕ) ↔
        Order.succ^[k] (f (s i) : ℕ) ≤ (f (s j) : ℕ)
      rw [succIterate_nat, succIterate_nat]
      by_cases hlt : s i < s j
      · have ha : (s i : ℕ) < (s j : ℕ) := hlt
        have hb : (f (s i) : ℕ) < (f (s j) : ℕ) := f.strictMono hlt
        have he := h.between _ _ hlt
        omega
      · have he : (s j : ℕ) ≤ (s i : ℕ) := le_of_not_gt hlt
        have he' : (f (s j) : ℕ) ≤ (f (s i) : ℕ) := f.monotone (le_of_not_gt hlt)
        have heq : (s i : ℕ) = (s j : ℕ) ↔ (f (s i) : ℕ) = (f (s j) : ℕ) :=
          Subtype.coe_injective.eq_iff.trans (f.injective.eq_iff.symm.trans Subtype.coe_injective.eq_iff.symm)
        omega

/-- Extend the matched finite labels to a permutation fixing zero. No
monotonicity outside the given finite set is asserted. -/
theorem Match.exists_perm {L : ℕ} {f : ↥(↑S : Set ℕ) ≃o ↥(↑T : Set ℕ)}
    (h : Match L f) (hL : 0 < L) :
    ∃ e : Equiv.Perm ℕ, e 0 = 0 ∧ ∀ a : ↥(↑S : Set ℕ), e a.val = (f a).val := by
  classical
  let W := insert 0 (S ∪ T)
  let D : Set ↥W := {x | x.val = 0 ∨ x.val ∈ S}
  let g (x : ↥W) : ℕ := if hx : x.val ∈ S then (f ⟨x.val,hx⟩).val else 0
  have zero_iff (a : ↥(↑S : Set ℕ)) : (f a).val = 0 ↔ a.val = 0 := by
    have he := h.before a
    omega
  have hg0 (x : ↥W) (hx : x.val = 0) : g x = 0 := by
    unfold g
    split
    · exact (zero_iff _).mpr hx
    · rfl
  have hmap : D.MapsTo g (↑W : Set ℕ) := by
    intro x hx
    unfold g
    split
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (f _).property)
    · exact Finset.mem_insert_self _ _
  have hinj : D.InjOn g := by
    intro x hx y hy he
    apply Subtype.ext
    by_cases hxS : x.val ∈ S <;> by_cases hyS : y.val ∈ S
    · have he' : (f ⟨x.val,hxS⟩).val = (f ⟨y.val,hyS⟩).val := by simpa [g,hxS,hyS] using he
      exact congrArg (Subtype.val : ↥(↑S : Set ℕ) → ℕ) (f.injective (Subtype.ext he'))
    · have he' : (f ⟨x.val,hxS⟩).val = 0 := by simpa [g,hxS,hyS] using he
      exact ((zero_iff _).mp he').trans ((hy.resolve_right hyS).symm)
    · have he' : (f ⟨y.val,hyS⟩).val = 0 := by simpa [g,hxS,hyS] using he.symm
      exact (hx.resolve_right hxS).trans ((zero_iff _).mp he').symm
    · exact (hx.resolve_right hxS).trans ((hy.resolve_right hyS).symm)
  obtain ⟨u,hu⟩ := hmap.exists_equiv_extend_of_card_eq (Fintype.card_coe W) hinj
  -- Extend the permutation of W by the identity on its complement.
  let e : Equiv.Perm ℕ := Equiv.Perm.extendDomain u (Equiv.refl ↥W)
  have he (x : ↥W) : e x.val = (u x).val := by
    exact Equiv.Perm.extendDomain_apply_image u (Equiv.refl ↥W) x
  refine ⟨e,?_,fun x => ?_⟩
  · let x : ↥W := ⟨0,Finset.mem_insert_self _ _⟩
    exact (he x).trans ((hu x (Or.inl rfl)).trans (hg0 x rfl))
  · let y : ↥W := ⟨x.val,Finset.mem_insert_of_mem (Finset.mem_union_left _ x.property)⟩
    exact (he y).trans ((hu y (Or.inr x.property)).trans (by simp [g,y]))

end YTheoryNIP.TruncatedGaps
