import YTheoryNIP

/-! Standalone check of Lemma 3.18 through the public library import. -/

#check YTheoryNIP.WeakPairLimit.exists_fullSpace_translated_limits
#print axioms YTheoryNIP.WeakPairLimit.exists_fullSpace_translated_limits

open YTheoryNIP YTheoryNIP.WeakPairLimit

-- A reader can recover all bounds and monotonicity on the common subsequence.
example {I : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [Countable I]
    {z : ℕ → StepThree.FullSpace I} (hz : WeaklyNull z) :
    ∃ L : Limits (fun n => omitLeastColumn (z n)), ∀ sign,
      Antitone (fun i => L.b i sign) ∧ Monotone (fun j => L.a j sign) ∧
      (∀ i, 0 ≤ L.b i sign ∧ L.b i sign ≤ L.κ) ∧
      (∀ j, 0 ≤ L.a j sign ∧ L.a j sign ≤ L.κ) := by
  obtain ⟨L, _⟩ := exists_fullSpace_translated_limits hz
  have h := weaklyNull_omitLeastColumn hz
  exact ⟨L, fun sign => ⟨L.b_antitone sign, L.a_monotone sign,
    fun i => L.b_bounds h i sign, fun j => L.a_bounds h j sign⟩⟩
