import YTheoryNIP.Classification
import YTheoryNIP.SpectrumCoding
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.Order.Hom.Lex

/-! The cardinality of the separable models up to real-linear Banach isometry. -/

namespace YTheoryNIP.SeparableSpectrum

open Classification ContinuousLogic IntrinsicFormula Cardinal Function
open scoped Cardinal

noncomputable section

/-- By Theorem 3.9, this quotient represents the isometry classes of all separable models. -/
def isometrySetoid : Setoid Presentation where
  r P Q := Nonempty (P.Space ≃ₗᵢ[ℝ] Q.Space)
  iseqv :=
    ⟨fun P => ⟨LinearIsometryEquiv.refl ℝ P.Space⟩,
      fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Spectrum := Quotient isometrySetoid

def classOf (P : Presentation) : Spectrum := Quotient.mk isometrySetoid P

theorem classOf_eq_iff {P Q : Presentation} :
    classOf P = classOf Q ↔ Nonempty (P.Space ≃ₗᵢ[ℝ] Q.Space) :=
  Quotient.eq_iff_equiv

section Models

variable {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    [TopologicalSpace.SeparableSpace M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [TopologicalSpace.SeparableSpace N]

/-- Associate a class to a separable model by choosing its presentation from Theorem 3.9. -/
def modelClass (h : Theory.Models theoryY (banachModel M)) : Spectrum :=
  classOf (Classical.choose (exists_presentation h))

theorem modelClass_eq_iff (h : Theory.Models theoryY (banachModel M))
    (h' : Theory.Models theoryY (banachModel N)) :
    modelClass h = modelClass h' ↔ Nonempty (M ≃ₗᵢ[ℝ] N) := by
  rcases Classical.choose_spec (exists_presentation h) with ⟨e⟩
  rcases Classical.choose_spec (exists_presentation h') with ⟨f⟩
  unfold modelClass
  rw [classOf_eq_iff]
  constructor
  · rintro ⟨g⟩
    exact ⟨e.symm.trans (g.trans f)⟩
  · rintro ⟨g⟩
    exact ⟨e.trans (g.trans f.symm)⟩

end Models

theorem modelClass_presentation (P : Presentation) :
    letI := P.space_separable
    modelClass P.models = classOf P := by
  letI := P.space_separable
  exact classOf_eq_iff.mpr (Classical.choose_spec (exists_presentation P.models))

/-- The model with coding index order and the zero Hilbert summand. -/
def codedPresentation (A : Set ℕ) : Presentation where
  Index := SpectrumOrders.SumOrder (SpectrumCoding.CodeOrder A)
  order := inferInstance
  countable := inferInstanceAs (Countable (ℕ ⊕ (SpectrumCoding.CodeOrder A × ℤ)))
  modelsNat := SpectrumOrders.sum_modelsNat (SpectrumCoding.CodeOrder A)
  Hilbert := StepThree.ZeroHilbert
  additive := inferInstance
  inner := inferInstance
  complete := inferInstance
  separable := inferInstance

/-- The family constructed from subsets of the naturals in the manuscript. -/
def codedClass (A : Set ℕ) : Spectrum := classOf (codedPresentation A)

theorem codedClass_injective : Injective codedClass := by
  intro A D h
  let P := codedPresentation A
  let Q := codedPresentation D
  obtain ⟨⟨e⟩, _⟩ := (P.isometry_iff Q).mp (classOf_eq_iff.mp h)
  let S := SpectrumOrders.SumOrder (SpectrumCoding.CodeOrder A)
  let T := SpectrumOrders.SumOrder (SpectrumCoding.CodeOrder D)
  letI : OrderBot S := SpectrumOrders.sumOrderBot _
  letI : OrderBot T := SpectrumOrders.sumOrderBot _
  let f : S ≃o T := e
  exact SpectrumCoding.subset_eq_of_orderIso A
    ((SpectrumOrders.blockOrderOfSum (SpectrumCoding.CodeOrder A)).trans
      ((SpectrumOrders.noninitialBlocksCongr f).trans
        (SpectrumOrders.blockOrderOfSum (SpectrumCoding.CodeOrder D)).symm))

theorem continuum_le_spectrum : 𝔠 ≤ #Spectrum := by
  simpa only [mk_set_nat, lift_continuum, lift_uzero] using
    (Cardinal.lift_mk_le_lift_mk_of_injective codedClass_injective)

private abbrev Blocks (P : Presentation) := IndexBlocks.NoninitialBlocks P.Index

private def label (P : Presentation) : Blocks P ↪ ℕ :=
  ⟨Classical.choose (exists_injective_nat (Blocks P)), Classical.choose_spec (exists_injective_nat (Blocks P))⟩

private def orderCode (P : Presentation) : Set (ℕ × ℕ) :=
  {p | ∃ a b : Blocks P, label P a = p.1 ∧ label P b = p.2 ∧ a ≤ b}

private theorem code_contains (P : Presentation) (a b : Blocks P) :
    (label P a, label P b) ∈ orderCode P ↔ a ≤ b := by
  constructor
  · rintro ⟨a', b', ha, hb, hab⟩
    exact (label P).injective ha ▸ (label P).injective hb ▸ hab
  · exact fun h => ⟨a, b, rfl, rfl, h⟩

private theorem diagonal_iff (P : Presentation) (n : ℕ) :
    (n, n) ∈ orderCode P ↔ n ∈ Set.range (label P) :=
  ⟨fun ⟨a, _, ha, _, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, a, ha, ha, le_rfl⟩⟩

private def dimensionCode (P : Presentation) : Option ℕ :=
  let d := HilbertDimension.dimension P.Hilbert
  if d < ℵ₀ then some d.toNat else none

private theorem orderIso_of_code_eq {P Q : Presentation} (h : orderCode P = orderCode Q) :
    Nonempty (P.Index ≃o Q.Index) := by
  have hr : Set.range (label P) = Set.range (label Q) := by
    ext n
    rw [← diagonal_iff, ← diagonal_iff, h]
  let f := Equiv.ofInjective (label P) (label P).injective
  let g := Equiv.ofInjective (label Q) (label Q).injective
  let e := f.trans ((Equiv.setCongr hr).trans g.symm)
  have he (a : Blocks P) : label Q (e a) = label P a :=
    congrArg Subtype.val (g.apply_symm_apply ((Equiv.setCongr hr) (f a)))
  let o : Blocks P ≃o Blocks Q :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        rw [← code_contains Q, he, he, ← h, code_contains P] }
  let p : P.Index ≃o IndexBlocks.OrderSum P.Index := IndexBlocks.decomposition_modelsNat P.modelsNat
  let q : Q.Index ≃o IndexBlocks.OrderSum Q.Index := IndexBlocks.decomposition_modelsNat Q.modelsNat
  exact ⟨p.trans (((OrderIso.refl ℕ).sumLexCongr (Prod.Lex.prodLexCongr o (OrderIso.refl ℤ))).trans q.symm)⟩

private theorem dimension_eq_of_code_eq {P Q : Presentation} (h : dimensionCode P = dimensionCode Q) :
    HilbertDimension.dimension P.Hilbert = HilbertDimension.dimension Q.Hilbert := by
  let d := HilbertDimension.dimension P.Hilbert
  let d' := HilbertDimension.dimension Q.Hilbert
  change (if d < ℵ₀ then some d.toNat else none) =
    (if d' < ℵ₀ then some d'.toNat else none) at h
  by_cases hd : d < ℵ₀ <;> by_cases hd' : d' < ℵ₀ <;> simp only [hd, hd', if_true, if_false,
    Option.some.injEq, reduceCtorEq] at h
  · exact (Cardinal.toNat_inj_of_lt_aleph0 hd hd').mp h
  · have hp := HilbertDimension.dimension_le_aleph0 P.Hilbert
    have hq := HilbertDimension.dimension_le_aleph0 Q.Hilbert
    exact (hp.antisymm (le_of_not_gt hd)).trans (hq.antisymm (le_of_not_gt hd')).symm

private def choosePresentation (q : Spectrum) : Presentation :=
  Classical.choose (Quotient.mk_surjective q)

private theorem choosePresentation_spec (q : Spectrum) : classOf (choosePresentation q) = q :=
  Classical.choose_spec (Quotient.mk_surjective q)

private def spectrumCode (q : Spectrum) : Set (ℕ × ℕ) × Option ℕ :=
  (orderCode (choosePresentation q), dimensionCode (choosePresentation q))

private theorem spectrumCode_injective : Injective spectrumCode := by
  intro p q h
  have ho := orderIso_of_code_eq (congrArg Prod.fst h)
  have hd := dimension_eq_of_code_eq (congrArg Prod.snd h)
  have he := ((choosePresentation p).isometry_iff (choosePresentation q)).mpr ⟨ho, hd⟩
  exact (choosePresentation_spec p).symm.trans ((classOf_eq_iff.mpr he).trans (choosePresentation_spec q))

theorem spectrum_le_continuum : #Spectrum ≤ 𝔠 := by
  have hc : #(Set (ℕ × ℕ) × Option ℕ) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_set, Cardinal.mk_eq_aleph0 (ℕ × ℕ), ← Cardinal.continuum]
    calc
      _ ≤ 𝔠 * ℵ₀ := by
        gcongr
        exact Cardinal.mk_le_aleph0
      _ = _ := Cardinal.continuum_mul_aleph0
  have hb := Cardinal.lift_mk_le_lift_mk_of_injective spectrumCode_injective
  rw [Cardinal.lift_uzero] at hb
  exact hb.trans (Cardinal.lift_continuum ▸ Cardinal.lift_le.mpr hc)

/-- Corollary `cor:separable-spectrum`. -/
theorem separable_spectrum : #Spectrum = 𝔠 :=
  le_antisymm spectrum_le_continuum continuum_le_spectrum

end
end YTheoryNIP.SeparableSpectrum
