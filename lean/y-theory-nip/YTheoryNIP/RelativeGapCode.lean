import YTheoryNIP.TruncatedGaps
import NormFormula.Combinatorics.SparseTypeTransport
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Hom.Set

/-! Polynomially many relative positions that preserve truncated gaps. -/

namespace YTheoryNIP.RelativeGapCode

open NormFormula.HalfGraph

noncomputable section

/-- Protect a bounded neighborhood of every named base point and the origin. -/
def protectedIndices (B : Finset ℕ) (L : ℕ) : Finset ℕ :=
  Finset.range (L+1) ∪ B.biUnion (fun b => Finset.Icc (b-(L+1)) (b+(L+1)))

theorem card_protected (B : Finset ℕ) (L : ℕ) :
    (protectedIndices B L).card ≤ (2*L+3)*(B.card+1) := by
  have h := Finset.card_biUnion_le_card_mul B (fun b => Finset.Icc (b-(L+1)) (b+(L+1)))
    (2*L+3) (fun b _ => by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ (Finset.range (L+1)).card +
      (B.biUnion (fun b => Finset.Icc (b-(L+1)) (b+(L+1)))).card := Finset.card_union_le _ _
    _ ≤ _ := by rw [Finset.card_range, Nat.mul_add, mul_one]; nlinarith

private theorem mem_protected_of_near {B : Finset ℕ} {L b t : ℕ}
    (hb : b ∈ B) (h₁ : b ≤ t+L+1) (h₂ : t ≤ b+L+1) : t ∈ protectedIndices B L :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_Icc.mpr ⟨by omega,h₂⟩⟩)

/-- Code the order type over the protected set and the truncated gaps
between all pairs of parameter labels. Repeated labels are allowed. -/
abbrev Code (B : Finset ℕ) (L k : ℕ) :=
  SparseOrderType (protectedIndices B L) k × (Fin k → Fin k → Fin (L+1))

def code (B : Finset ℕ) (L : ℕ) {k : ℕ} (a : Fin k → ℕ) : Code B L k :=
  ⟨sparseOrderType (protectedIndices B L) (fun _ => .first) a,
    fun i j => ⟨min (a j-a i-1) L, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

/-- The ambient code space has polynomial size of degree k. -/
theorem card_code_le (B : Finset ℕ) (L k : ℕ) :
    Fintype.card (Code B L k) ≤
      (orderTypeConstant k * (L+1)^(k*k) * (4*L+7)^k) * (B.card+1)^k := by
  change Fintype.card (SparseOrderType (protectedIndices B L) k ×
    (Fin k → Fin k → Fin (L+1))) ≤ _
  rw [Fintype.card_prod,card_sparseOrderType]
  simp only [Fintype.card_fun,Fintype.card_fin]
  rw [← pow_mul]
  have hbase : 2*(protectedIndices B L).card+1 ≤ (4*L+7)*(B.card+1) := by
    nlinarith [card_protected B L, Nat.zero_le B.card]
  calc
    _ ≤ orderTypeConstant k * ((4*L+7)*(B.card+1))^k * (L+1)^(k*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
    _ = _ := by rw [mul_pow]; ring

abbrev support {k : ℕ} (a : Fin k → ℕ) : Finset ℕ := Finset.univ.image a

private def Paired (B : Finset ℕ) {k : ℕ} (a b : Fin k → ℕ) (x y : ℕ) : Prop :=
  (x = y ∧ x ∈ B) ∨ ∃ i, x = a i ∧ y = b i

private theorem pair_lt {B : Finset ℕ} {L k : ℕ} {a b : Fin k → ℕ}
    (h : code B L a = code B L b) {x x' y y' : ℕ}
    (hx : Paired B a b x x') (hy : Paired B a b y y') : x < y ↔ x' < y' := by
  have he := congrArg Prod.fst h
  rcases hx with ⟨rfl,hx⟩ | ⟨i,rfl,rfl⟩ <;> rcases hy with ⟨rfl,hy⟩ | ⟨j,rfl,rfl⟩
  · rfl
  · exact (sparseOrderType_eq_preserves_protected_relations he j
      (mem_protected_of_near hx (by omega) (by omega))).2.2
  · exact (sparseOrderType_eq_preserves_protected_relations he i
      (mem_protected_of_near hy (by omega) (by omega))).1
  · exact sparseOrderType_eq_preserves_pair_lt he i j

private theorem pair_eq {B : Finset ℕ} {L k : ℕ} {a b : Fin k → ℕ}
    (h : code B L a = code B L b) {x x' y y' : ℕ}
    (hx : Paired B a b x x') (hy : Paired B a b y y') : x = y ↔ x' = y' := by
  have h₁ := pair_lt h hx hy
  have h₂ := pair_lt h hy hx
  omega

private theorem point_eq_of_protected {B : Finset ℕ} {L k : ℕ} {a b : Fin k → ℕ}
    (h : code B L a = code B L b) (i : Fin k) {x : ℕ}
    (hx : x ∈ protectedIndices B L) :
    (a i = x ↔ b i = x) :=
  (sparseOrderType_eq_preserves_protected_relations (congrArg Prod.fst h) i hx).2.1

private theorem pair_initial {B : Finset ℕ} {L k : ℕ} {a b : Fin k → ℕ}
    (h : code B L a = code B L b) {x y : ℕ} (hx : Paired B a b x y) :
    min x L = min y L := by
  rcases hx with ⟨rfl,_⟩ | ⟨i,rfl,rfl⟩
  · rfl
  · by_cases ha : a i < L
    · have hm : a i ∈ protectedIndices B L := Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      rw [← (point_eq_of_protected h i hm).mp rfl]
    · by_cases hb : b i < L
      · have hm : b i ∈ protectedIndices B L := Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
        rw [(point_eq_of_protected h i hm).mpr rfl]
      · omega

private theorem pair_gap {B : Finset ℕ} {L k : ℕ} {a b : Fin k → ℕ}
    (h : code B L a = code B L b) {x x' y y' : ℕ}
    (hx : Paired B a b x x') (hy : Paired B a b y y') (hlt : x < y) :
    min (y-x-1) L = min (y'-x'-1) L := by
  have hlt' := (pair_lt h hx hy).mp hlt
  rcases hx with ⟨rfl,hx⟩ | ⟨i,rfl,rfl⟩ <;> rcases hy with ⟨rfl,hy⟩ | ⟨j,rfl,rfl⟩
  · rfl
  · by_cases ha : a j-x-1 < L
    · have hm := mem_protected_of_near hx (t := a j) (L := L) (by omega) (by omega)
      rw [← (point_eq_of_protected h j hm).mp rfl]
    · by_cases hb : b j-x-1 < L
      · have hm := mem_protected_of_near hx (t := b j) (L := L) (by omega) (by omega)
        rw [(point_eq_of_protected h j hm).mpr rfl]
      · omega
  · by_cases ha : y-a i-1 < L
    · have hm := mem_protected_of_near hy (t := a i) (L := L) (by omega) (by omega)
      rw [← (point_eq_of_protected h i hm).mp rfl]
    · by_cases hb : y-b i-1 < L
      · have hm := mem_protected_of_near hy (t := b i) (L := L) (by omega) (by omega)
        rw [(point_eq_of_protected h i hm).mpr rfl]
      · omega
  · exact congrArg Fin.val (congrFun (congrFun (congrArg Prod.snd h) i) j)

/-- Equality of codes gives the prescribed order isomorphism of the unions.
It fixes the base and transports every parameter label and all truncated gaps. -/
theorem exists_match {B : Finset ℕ} {L k : ℕ} {a b : Fin k → ℕ}
    (h : code B L a = code B L b) :
    ∃ f : ↥(↑(B ∪ support a) : Set ℕ) ≃o ↥(↑(B ∪ support b) : Set ℕ),
      TruncatedGaps.Match L f ∧
      (∀ x, x.val ∈ B → (f x).val = x.val) ∧
      (∀ (x : ↥(↑(B ∪ support a) : Set ℕ)) i, x.val = a i → (f x).val = b i) := by
  classical
  let A := ↥(↑(B ∪ support a) : Set ℕ)
  let C := ↥(↑(B ∪ support b) : Set ℕ)
  have hleft (x : A) : ∃ y : C, Paired B a b x.val y.val := by
    rcases Finset.mem_union.mp x.property with hx | hx
    · exact ⟨⟨x.val,Finset.mem_union_left _ hx⟩,Or.inl ⟨rfl,hx⟩⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨⟨b i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
        Or.inr ⟨i,hi.symm,rfl⟩⟩
  have hright (y : C) : ∃ x : A, Paired B a b x.val y.val := by
    rcases Finset.mem_union.mp y.property with hy | hy
    · exact ⟨⟨y.val,Finset.mem_union_left _ hy⟩,Or.inl ⟨rfl,hy⟩⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
      exact ⟨⟨a i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
        Or.inr ⟨i,rfl,hi.symm⟩⟩
  choose f hf using hleft
  have hm : StrictMono f := fun x y hxy => (pair_lt h (hf x) (hf y)).mp hxy
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hright y
    exact ⟨x,Subtype.ext ((pair_eq h (hf x) hx).mp rfl)⟩
  let e := hm.orderIsoOfSurjective f hs
  refine ⟨e,⟨fun x _ => pair_initial h (hf x),fun x y hxy _ => pair_gap h (hf x) (hf y) hxy⟩,?_,?_⟩
  · intro x hx
    exact (pair_eq h (hf x) (Or.inl ⟨rfl,hx⟩)).mp rfl
  · intro x i hi
    exact (pair_eq h (hf x) (Or.inr ⟨i,hi,rfl⟩)).mp rfl

end
end YTheoryNIP.RelativeGapCode
