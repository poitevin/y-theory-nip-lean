import YTheoryNIP.IntrinsicFormula

/-! The mixed Hilbert-ball and discrete-order language from the NIP argument. -/

namespace YTheoryNIP.AuxiliaryLanguage

open ContinuousLogic ContinuousLogic.Examples
open scoped NNReal Classical

noncomputable section

universe u

/-- `none` is the discrete index sort and `some r` is the Hilbert ball
of radius `r`. -/
abbrev AuxSort := Option ℚ≥0

inductive Function : {n : ℕ} → (Fin n → AuxSort) → AuxSort → Type
  | hilbert {n : ℕ} {Γ : Fin n → ℚ≥0} {r : ℚ≥0} (f : RationalBallFunction Γ r) :
      Function (fun i => some (Γ i)) (some r)
  | row : Function (fun _ : Fin 1 => none) (some 1)
  | col : Function (fun _ : Fin 1 => none) (some 1)

inductive Predicate : {n : ℕ} → (Fin n → AuxSort) → Type
  | lt : Predicate (fun _ : Fin 2 => none)

private def bound : AuxSort → ℝ≥0
  | none => 1
  | some r => rationalBallMetricBound r

private theorem bound_pos (s : AuxSort) : 0 < bound s := by
  cases s with
  | none => exact zero_lt_one
  | some r => exact rationalBallMetricBound_pos r

private def funModulus {n : ℕ} {Γ : Fin n → AuxSort} {r : AuxSort} :
    Function Γ r → DistanceControl
  | .hilbert f => rationalBanachBallSignature.{0}.functionModulus f
  | .row | .col => DistanceControl.lipschitz 2

/-- The inner product can be defined by polarization in the Hilbert
reduct. The primitive additional symbols are the order and the two
maps from the index sort into the unit Hilbert ball. -/
def language : Signature.{0,0,0} where
  SortType := AuxSort
  Function := Function
  Predicate := Predicate
  metricBound := bound
  metricBound_pos := bound_pos
  functionModulus := funModulus
  predicateModulus := fun _ => DistanceControl.id
  functionModulus_continuous := by
    intro n Γ r f
    cases f with
    | hilbert f => exact rationalBanachBallSignature.{0}.functionModulus_continuous f
    | row | col => exact DistanceControl.continuous_lipschitz 2
  predicateModulus_continuous := fun _ => DistanceControl.continuous_id

private def discreteDist {I : Type*} (i j : I) : ℝ :=
  if i = j then 0 else 1

/-- The metric on the discrete index sort is exactly the zero-one metric. -/
@[implicit_reducible]
def discreteMetric (I : Type*) : MetricSpace I where
  dist := discreteDist
  dist_self i := if_pos rfl
  dist_comm i j := by simp [discreteDist, eq_comm]
  dist_triangle i j k := by
    by_cases hij : i = j
    · subst j
      simp [discreteDist]
    · by_cases hjk : j = k
      · subst k
        simp [discreteDist]
      · simp [discreteDist, hij, hjk]
        split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    simp [discreteDist, hne] at h

/-- Values of the two named maps in a standard Hilbert presentation. -/
structure Axes (I H : Type*) [Norm H] where
  E : I → RationalNormBall H 1
  F : I → RationalNormBall H 1

abbrev Carrier (I H : Type u) [Norm H] : AuxSort → Type _
  | none => I
  | some r => RationalNormBall H r

variable {I H : Type u} [Nonempty I] [LT I]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

@[implicit_reducible]
private def carrierMetric : (s : AuxSort) → MetricSpace (Carrier I H s)
  | none => discreteMetric I
  | some _ => inferInstance

private instance (s : AuxSort) : PseudoMetricSpace (Carrier I H s) :=
  (carrierMetric (I := I) (H := H) s).toPseudoMetricSpace

private def hilbertStructure : Structure.{0,0,0,u} rationalBanachBallSignature.{0} :=
  standardRationalBanachBallStructure (E := H)

private def functions (A : Axes I H) :
    ∀ {n : ℕ} {Γ : Fin n → AuxSort} {r : AuxSort}, Function Γ r →
      Assignment (L := language) (Carrier I H) Γ → Carrier I H r
  | _, _, _, .hilbert f, a => (hilbertStructure (H := H)).functionInterpretation f a
  | _, _, _, .row, a => A.E (a 0)
  | _, _, _, .col, a => A.F (a 0)

private def predicates :
    ∀ {n : ℕ} {Γ : Fin n → AuxSort}, Predicate Γ →
      Assignment (L := language) (Carrier I H) Γ → TruthValue
  | _, _, .lt, a => if a 0 < a 1 then falseValue else trueValue

omit [Nonempty I] [LT I] in
private theorem axis_control (v : I → RationalNormBall H 1)
    (a b : Assignment (L := language) (Carrier I H) (fun _ : Fin 1 => none)) :
    nndist (v (a 0)) (v (b 0)) ≤ 2 * tupleNNDist (L := language) (Carrier I H) a b := by
  by_cases h : a 0 = b 0
  · simp [h]
  · have hd : (1 : ℝ≥0) ≤ tupleNNDist (L := language) (Carrier I H) a b := by
      have he := nndist_le_tupleNNDist (L := language) (Carrier I H) a b 0
      letI : MetricSpace I := discreteMetric I
      rwa [show nndist (a 0 : I) (b 0 : I) = 1 by
        apply NNReal.eq
        rw [coe_nndist]
        exact if_neg h] at he
    have hb := (hilbertStructure (H := H)).diameter_le (1 : ℚ≥0) (v (a 0)) (v (b 0))
    have hb' : nndist (v (a 0)) (v (b 0)) ≤ (2 : ℝ≥0) := by
      change nndist (v (a 0)) (v (b 0)) ≤ rationalBallMetricBound 1 at hb
      simpa [rationalBallMetricBound] using hb
    exact hb'.trans (by simpa using mul_le_mul_of_nonneg_left hd (zero_le (2 : ℝ≥0)))

/-- Standard interpretation on the actual closed Hilbert balls and the
zero-one metric order sort. -/
def standard (A : Axes I H) : Structure language where
  Carrier := Carrier I H
  carrierNonempty
    | none => inferInstance
    | some r => ⟨rationalBallZero (E := H) r⟩
  carrierPseudoMetric := fun s => (carrierMetric s).toPseudoMetricSpace
  diameter_le := by
    intro s x y
    cases s with
    | none =>
      letI : MetricSpace I := discreteMetric I
      change nndist (x : I) (y : I) ≤ (1 : ℝ≥0)
      rw [← NNReal.coe_le_coe, coe_nndist]
      change discreteDist x y ≤ (1 : ℝ)
      unfold discreteDist
      split_ifs <;> norm_num
    | some r => exact (hilbertStructure (H := H)).diameter_le r x y
  functionInterpretation := functions A
  predicateInterpretation := predicates
  function_control := by
    intro n Γ r f a b
    cases f with
    | hilbert f => exact (hilbertStructure (H := H)).function_control f a b
    | row => exact axis_control A.E a b
    | col => exact axis_control A.F a b
  predicate_control := by
    intro n Γ p a b
    cases p with
    | lt =>
      by_cases h : ∀ i, a i = b i
      · rw [funext h, nndist_self]
        exact zero_le _
      · push Not at h
        obtain ⟨i,hi⟩ := h
        have hd : (1 : ℝ≥0) ≤ tupleNNDist (L := language) (Carrier I H) a b := by
          have he := nndist_le_tupleNNDist (L := language) (Carrier I H) a b i
          letI : MetricSpace I := discreteMetric I
          rwa [show nndist (a i : I) (b i : I) = 1 by
            apply NNReal.eq
            rw [coe_nndist]
            exact if_neg hi] at he
        have hbound : nndist (predicates (H := H) Predicate.lt a) (predicates (H := H) Predicate.lt b) ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nndist]
          change |(predicates (H := H) Predicate.lt a : ℝ) -
            (predicates (H := H) Predicate.lt b : ℝ)| ≤ 1
          have ha := (predicates (H := H) Predicate.lt a).property
          have hb := (predicates (H := H) Predicate.lt b).property
          exact abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
        exact hbound.trans hd
  eq_of_nndist_eq_zero := by
    intro s x y h
    exact (@nndist_eq_zero _ (carrierMetric s) _ _).mp h

theorem standard_index_dist (A : Axes I H) (x y : (standard A).toPrestructure.Carrier none) :
    dist x y = if (x : I) = (y : I) then 0 else 1 := rfl

@[simp] theorem standard_row (A : Axes I H) (i : I) :
    (standard A).functionInterpretation Function.row (fun _ => i) = A.E i := rfl

@[simp] theorem standard_col (A : Axes I H) (i : I) :
    (standard A).functionInterpretation Function.col (fun _ => i) = A.F i := rfl

@[simp] theorem standard_lt (A : Axes I H) (a : Fin 2 → I) :
    (standard A).predicateInterpretation Predicate.lt a =
      if a 0 < a 1 then falseValue else trueValue := rfl

end
end YTheoryNIP.AuxiliaryLanguage
