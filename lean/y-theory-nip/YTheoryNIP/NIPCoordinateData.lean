import YTheoryNIP.FormulaApproximation
import NormFormula.Combinatorics.CoordinateTruncation
import NormFormula.Combinatorics.SparseOrderType
import Mathlib.Data.Finset.Sort

/-! The bounded coordinate data entering the parameter code. -/

namespace YTheoryNIP.NIPCoordinateData

open NormFormula.HalfGraph FormulaApproximation
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped NNReal RealInnerProductSpace

noncomputable section

/-- The union of the two sets of large coordinate indices of a vector. -/
def large (η : ℝ) (hη : 0 < η) (x : Y) : Finset ℕ :=
  (largeCoordinates_finite x.toHilbert.fst hη).toFinset ∪
    (largeCoordinates_finite x.toHilbert.snd hη).toFinset

theorem abs_coordinate_lt_of_not_mem {η : ℝ} {hη : 0 < η} {x : Y} {i : ℕ}
    (h : i ∉ large η hη x) (side : Bool) : |coordinate side x i| < η := by
  have hh := Finset.notMem_union.mp h
  cases side
  · apply lt_of_not_ge
    intro he
    exact hh.1 ((Set.Finite.mem_toFinset _).mpr he)
  · apply lt_of_not_ge
    intro he
    exact hh.2 ((Set.Finite.mem_toFinset _).mpr he)

theorem card_large_le {η R : ℝ} (hη : 0 < η) (x : Y) (hx : ‖x.toHilbert‖ ≤ R) :
    (large η hη x).card ≤ ⌊R^2 / η^2⌋₊ := by
  apply (Finset.card_union_le _ _).trans
  change _ ≤ _
  rw [← Set.ncard_eq_toFinset_card _ (largeCoordinates_finite x.toHilbert.fst hη),
    ← Set.ncard_eq_toFinset_card _ (largeCoordinates_finite x.toHilbert.snd hη)]
  exact pairLargeCoordinateCount_le_floor x.toHilbert hx hη

/-- The support of all coefficients above the threshold in a finite tuple. -/
def largeTuple {k : ℕ} {Γ : Context language k} (η : ℝ) (hη : 0 < η)
    (x : concreteY.Assignment Γ) : Finset ℕ :=
  rowIndexSet (fun i => large η hη (x i).val)

theorem card_largeTuple_le {k : ℕ} {Γ : Context language k} {η R : ℝ} (hη : 0 < η)
    (x : concreteY.Assignment Γ) (hx : ∀ i, ‖(x i).val.toHilbert‖ ≤ R) :
    (largeTuple η hη x).card ≤ k * ⌊R^2 / η^2⌋₊ := by
  simpa only [Fintype.card_fin] using card_rowIndexSet_le (fun i => large η hη (x i).val)
    _ (fun i => card_large_le hη _ (hx i))

theorem abs_coordinate_lt_outside_tuple {k : ℕ} {Γ : Context language k} {η : ℝ} (hη : 0 < η)
    (x : concreteY.Assignment Γ) (i : Fin k) (side : Bool) {j : ℕ}
    (hj : j ∉ largeTuple η hη x) : |coordinate side (x i).val j| < η := by
  apply abs_coordinate_lt_of_not_mem (hη := hη) _ side
  exact fun h => hj (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)

/-- An enumeration of a bounded finite set padded by copies of zero. -/
def padding (T : Finset ℕ) {K : ℕ} (i : Fin K) : ℕ :=
  if hi : i.val < T.card then T.orderEmbOfFin rfl ⟨i.val,hi⟩ else 0

theorem mem_image_padding {T : Finset ℕ} {K : ℕ} (hK : T.card ≤ K) :
    T ⊆ Finset.univ.image (padding T (K := K)) := by
  intro t ht
  obtain ⟨i,hi⟩ := (T.orderIsoOfFin rfl).surjective ⟨t,ht⟩
  refine Finset.mem_image.mpr ⟨⟨i.val,i.isLt.trans_le hK⟩,Finset.mem_univ _,?_⟩
  simpa [padding,i.isLt] using congrArg Subtype.val hi

theorem abs_coordinate_le (x : Y) (side : Bool) (i : ℕ) :
    |coordinate side x i| ≤ ‖x.toHilbert‖ := by
  cases side
  · change |x.toHilbert.fst i| ≤ _
    exact (by simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x.toHilbert.fst i :
      |x.toHilbert.fst i| ≤ ‖x.toHilbert.fst‖).trans (WithLp.norm_fst_le (p := 2) _ x.toHilbert)
  · change |x.toHilbert.snd i| ≤ _
    exact (by simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x.toHilbert.snd i :
      |x.toHilbert.snd i| ≤ ‖x.toHilbert.snd‖).trans (WithLp.norm_snd_le (p := 2) _ x.toHilbert)

/-- Finite mesh for a common bounded interval. The choice of code outside
the interval has no role. -/
def meshSize (R η : ℝ) : ℕ := ⌊(2*R)/η⌋₊ + 1

def mesh (R η : ℝ) (hη : 0 < η) (x : ℝ) : Fin (meshSize R η) :=
  if hx : |x| ≤ R then
    ⟨⌊(x+R)/η⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hη.le))⟩
  else ⟨0,Nat.succ_pos _⟩

theorem mesh_close {R η x y : ℝ} (hη : 0 < η) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (h : mesh R η hη x = mesh R η hη y) : |x-y| < η := by
  have h' : ⌊(x+R)/η⌋₊ = ⌊(y+R)/η⌋₊ := by
    simpa [mesh,hx,hy] using congrArg Fin.val h
  have hfloorx := Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hx).1]) hη.le :
    0 ≤ (x+R)/η)
  have hfloory := Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hy).1]) hη.le :
    0 ≤ (y+R)/η)
  have hltx := Nat.lt_floor_add_one ((x+R)/η)
  have hlty := Nat.lt_floor_add_one ((y+R)/η)
  rw [h'] at hfloorx hltx
  rw [abs_lt]
  constructor
  · have h₁ := (le_div_iff₀ hη).mp hfloorx
    have h₂ := (div_lt_iff₀ hη).mp hlty
    linarith
  · have h₁ := (le_div_iff₀ hη).mp hfloory
    have h₂ := (div_lt_iff₀ hη).mp hltx
    linarith

end
end YTheoryNIP.NIPCoordinateData
