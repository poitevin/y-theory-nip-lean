import YTheoryNIP.DeterminedSubsets
import YTheoryNIP.FiniteIPTransfer

/-! The complete pure rational Banach-ball theory of Y is NIP. -/

namespace YTheoryNIP.FullNIP

open ContinuousLogic IntrinsicFormula NIPPatterns

noncomputable section

universe u

variable {m k : ℕ} {Γ : Context language (m+k)}

/-- The common-threshold infinite independence property. Low and high
values are required on any two disjoint finite sets of row indices. -/
def InfiniteIP (M : Prestructure.{0,0,0,u} language)
    (φ : Formula language Γ) (r s : ℝ) : Prop :=
  ∃ rows : ℕ → Row M Γ, ∀ E F : Finset ℕ, Disjoint E F →
    ∃ y : Parameter M Γ,
      (∀ i ∈ E, value M φ (rows i) y ≤ r) ∧ ∀ i ∈ F, s ≤ value M φ (rows i) y

theorem finite_pattern_of_infinite (M : Prestructure.{0,0,0,u} language)
    (φ : Formula language Γ) {r s : ℝ} (h : InfiniteIP M φ r s) (n : ℕ) :
    ∃ rows : Fin n → Row M Γ, NormFormula.IsIPPattern
      (fun i y => value M φ (rows i) y) r s := by
  obtain ⟨rows,hw⟩ := h
  refine ⟨fun i => rows i.val,fun S => ?_⟩
  let e : Fin n ↪ ℕ := Fin.valEmbedding
  obtain ⟨y,hlo,hhi⟩ := hw ((Finset.univ \ S).map e) (S.map e)
    ((Finset.disjoint_map e).mpr Finset.sdiff_disjoint)
  refine ⟨y,?_,?_⟩
  · intro i hi
    exact hhi i.val (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro i hi
    exact hlo i.val (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)

/-- A bound uniform over all models on the size of finite IP patterns
at any fixed positive gap. -/
theorem uniform_finite_ip_bound (φ : Formula language Γ) {r s : ℝ} (hrs : r < s) :
    ∃ N : ℕ, ∀ (M : Prestructure.{0,0,0,u} language), theoryY.Models M →
      ∀ n, N ≤ n → ∀ rows : Fin n → Row M Γ,
        ¬ NormFormula.IsIPPattern (fun i y => value M φ (rows i) y) r s := by
  let γ : ℝ := (s-r)/4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hgap : r+γ < s-γ := by dsimp [γ]; linarith
  obtain ⟨C,A,hpoly⟩ := DeterminedSubsets.determined_subsets_polynomial φ hgap
  obtain ⟨N,hN⟩ := NormFormula.exists_polynomial_lt_two_pow_bound C A
  refine ⟨N,fun M hM n hn rows hpat => ?_⟩
  obtain ⟨a,ha⟩ := FiniteIPTransfer.transfer_finite_pattern M hM φ n hγ ⟨rows,hpat⟩
  let v := fun i y => value concreteY φ (a i) y
  have hall : determined v (r+γ) (s-γ) = Finset.univ := by
    ext S
    exact iff_of_true (mem_determined.mpr (ha S)) (Finset.mem_univ S)
  have hcount := hpoly n a
  change (determined v (r+γ) (s-γ)).card ≤ _ at hcount
  rw [hall,Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at hcount
  exact (hN n hn).not_ge hcount

/-- NIP for every finite division of the variables of every formula in
the complete rational-ball theory. -/
def IsNIP (T : Theory language) : Prop :=
  ∀ {m k : ℕ} {Γ : Context language (m+k)} (φ : Formula language Γ)
    (M : Prestructure.{0,0,0,u} language), T.Models M →
    ∀ {r s : ℝ}, r < s → ¬ InfiniteIP M φ r s

/-- The full NIP theorem for the complete pure rational Banach-ball theory of Y. -/
theorem theoryY_nip : IsNIP.{u} theoryY := by
  intro m k Γ φ M hM r s hrs h
  obtain ⟨N,hN⟩ := uniform_finite_ip_bound φ hrs
  obtain ⟨rows,hrows⟩ := finite_pattern_of_infinite M φ h N
  exact hN M hM N le_rfl rows hrows

end
end YTheoryNIP.FullNIP
