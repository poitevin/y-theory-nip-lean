import YTheoryNIP.OrderPresentation
import Mathlib.Order.Quotient
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sum.Order

/-! Decomposition of a model of the natural-number order into convex blocks. -/

namespace YTheoryNIP.IndexBlocks

open Set Function Relation Order
open Sum.Lex Prod.Lex

noncomputable section

variable {I : Type*} [LinearOrder I]

/-- The closed interval between the two points is finite. -/
def Related (a b : I) : Prop := (Set.uIcc a b).Finite

theorem related_equivalence : Equivalence (Related (I := I)) where
  refl a := by simp [Related]
  symm := by
    intro a b h
    simpa only [Related, uIcc_comm b a] using h
  trans := fun h₁ h₂ => (h₁.union h₂).subset uIcc_subset_uIcc_union_uIcc

def blockSetoid (I : Type*) [LinearOrder I] : Setoid I :=
  ⟨Related, related_equivalence⟩

theorem related_convex (a : I) : OrdConnected {x | Related a x} :=
  ordConnected_of_uIcc_subset_left fun _ hx _ hy =>
    hx.subset (uIcc_subset_uIcc_left hy)

/-- The actual quotient by the finite-interval relation, ordered by its convex classes. -/
abbrev BlockOrder (I : Type*) [LinearOrder I] := Quotient (blockSetoid I)

def blockOf (a : I) : BlockOrder I := Quotient.mk (blockSetoid I) a

@[simp] theorem blockOf_eq_iff {a b : I} : blockOf a = blockOf b ↔ Related a b :=
  Quotient.eq_iff_equiv

theorem blockOf_surjective : Surjective (blockOf (I := I)) :=
  Quotient.mk_surjective

abbrev Block (b : BlockOrder I) := {a : I // blockOf a = b}

theorem block_convex (b : BlockOrder I) : OrdConnected (blockOf ⁻¹' {b}) := by
  obtain ⟨a, rfl⟩ := blockOf_surjective b
  convert related_convex a using 1
  ext x
  exact blockOf_eq_iff.trans ⟨related_equivalence.symm, related_equivalence.symm⟩

private instance quotientConvex (I : Type*) [LinearOrder I] :
    ∀ b : BlockOrder I, OrdConnected (Quotient.mk (blockSetoid I) ⁻¹' {b}) :=
  block_convex

instance blockLinearOrder : LinearOrder (BlockOrder I) := by
  classical
  exact Quotient.instLinearOrder

theorem blockOf_lt_iff {a b : I} : blockOf a < blockOf b ↔ a < b ∧ ¬ Related a b := by
  classical
  exact Quotient.mk_lt_mk

theorem blockOf_monotone : Monotone (blockOf (I := I)) :=
  Quotient.mk_monotone

instance blockNonempty (b : BlockOrder I) : Nonempty (Block b) := by
  obtain ⟨a, ha⟩ := blockOf_surjective b
  exact ⟨⟨a, ha⟩⟩

private instance blockLocallyFinite (b : BlockOrder I) : LocallyFiniteOrder (Block b) :=
  LocallyFiniteOrder.ofFiniteIcc fun a c =>
    ((blockOf_eq_iff.mp (a.property.trans c.property.symm)).subset Icc_subset_uIcc)
      |>.preimage_embedding ⟨Subtype.val, Subtype.val_injective⟩

private theorem covBy_related {a b : I} (h : a ⋖ b) : Related a b := by
  rw [Related, uIcc_of_le h.le]
  exact (Set.finite_singleton b).insert a |>.subset (fun _ hz => by
    have hp := h.eq_or_eq hz.1 hz.2
    simpa only [mem_insert_iff, mem_singleton_iff] using hp)

private theorem block_covBy {b : BlockOrder I} {x y : Block b} (h : x ⋖ y) : x.val ⋖ y.val := by
  refine ⟨h.lt, fun z hx hy => ?_⟩
  have hz := (block_convex b).out x.property y.property ⟨hx.le, hy.le⟩
  exact h.2 (show x < (⟨z, hz⟩ : Block b) from hx) (show (⟨z, hz⟩ : Block b) < y from hy)

/-- Finite successor or predecessor steps, including the empty path. -/
theorem related_iff_steps {a b : I} :
    Related a b ↔ ReflTransGen (fun x y : I => x ⋖ y ∨ y ⋖ x) a b := by
  have forward {a b : I} (hab : a ≤ b) (hr : Related a b) :
      ReflTransGen (fun x y : I => x ⋖ y ∨ y ⋖ x) a b := by
    let A := Block (blockOf a)
    letI : SuccOrder A := LinearLocallyFiniteOrder.succOrder A
    let x : A := ⟨a, rfl⟩
    let y : A := ⟨b, (blockOf_eq_iff.mpr hr).symm⟩
    obtain ⟨n, hn⟩ := exists_succ_iterate_of_le (show x ≤ y from hab)
    have path (m : ℕ) : ReflTransGen (fun x y : I => x ⋖ y ∨ y ⋖ x) a
        ((succ^[m] x).val) := by
      induction m with
      | zero => exact .refl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases (Order.le_succ (succ^[m] x)).eq_or_lt with he | hl
        · rw [← he]
          exact ih
        · exact ih.tail (Or.inl (block_covBy (Order.covBy_succ_of_not_isMax (not_isMax_of_lt hl))))
    simpa only [hn] using path n
  constructor
  · intro h
    rcases le_total a b with hab | hba
    · exact forward hab h
    · exact ReflTransGen.symmetric (fun _ _ h' => h'.symm) (forward hba (related_equivalence.symm h))
  · intro h
    induction h with
    | refl => exact related_equivalence.refl _
    | tail _ hs hi =>
      exact related_equivalence.trans hi (hs.elim covBy_related (related_equivalence.symm ∘ covBy_related))

section Discrete

variable [OrderBot I]

/-- The ordered set of all blocks after the block of the least point. -/
abbrev NoninitialBlocks (I : Type*) [LinearOrder I] [OrderBot I] :=
  {b : BlockOrder I // blockOf (⊥ : I) < b}

instance noninitialBlocksCountable [Countable I] : Countable (NoninitialBlocks I) :=
  inferInstance

variable [NoMaxOrder I] [SuccOrder I]

@[implicit_reducible] private def blockNoMax (b : BlockOrder I) : NoMaxOrder (Block b) where
  exists_gt x :=
    ⟨⟨succ x.val, (blockOf_eq_iff.mpr (covBy_related (covBy_succ x.val))).symm.trans x.property⟩,
      lt_succ x.val⟩

/-- The initial block has type `ω`. -/
def initialIso : Block (blockOf (⊥ : I)) ≃o ℕ := by
  let A := Block (blockOf (⊥ : I))
  letI : OrderBot A := { bot := ⟨⊥, rfl⟩, bot_le := fun _ => bot_le }
  letI : NoMaxOrder A := blockNoMax _
  letI : SuccOrder A := LinearLocallyFiniteOrder.succOrder A
  letI : PredOrder A := LinearLocallyFiniteOrder.predOrder A
  exact orderIsoNatOfLinearSuccPredArch

/-- The points in the initial block are exactly the finite successors of the least point. -/
theorem initial_iff_succ_iterate (a : I) :
    blockOf a = blockOf (⊥ : I) ↔ ∃ n : ℕ, succ^[n] (⊥ : I) = a := by
  let A := Block (blockOf (⊥ : I))
  letI : OrderBot A := { bot := ⟨⊥, rfl⟩, bot_le := fun _ => bot_le }
  letI : NoMaxOrder A := blockNoMax _
  letI : SuccOrder A := LinearLocallyFiniteOrder.succOrder A
  have hi (n : ℕ) : ((succ^[n] (⊥ : A)).val) = succ^[n] (⊥ : I) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [← ih]
      exact (block_covBy (Order.covBy_succ (succ^[n] (⊥ : A)))).succ_eq.symm
  constructor
  · intro h
    let x : A := ⟨a, h⟩
    obtain ⟨n, hn⟩ := exists_succ_iterate_of_le (bot_le : ⊥ ≤ x)
    exact ⟨n, (hi n).symm.trans (congrArg Subtype.val hn)⟩
  · rintro ⟨n, rfl⟩
    rw [← hi n]
    exact (succ^[n] (⊥ : A)).property

variable (predExists : ∀ a : I, ⊥ < a → ∃ b, b ⋖ a)

include predExists

@[implicit_reducible] private def blockNoMin (b : NoninitialBlocks I) : NoMinOrder (Block b.val) where
  exists_lt x := by
    have hclass : blockOf (⊥ : I) < blockOf x.val := by
      rw [x.property]
      exact b.property
    have hx : (⊥ : I) < x.val := (blockOf_lt_iff.mp hclass).1
    obtain ⟨y, hy⟩ := predExists x.val hx
    exact ⟨⟨y, (blockOf_eq_iff.mpr (covBy_related hy)).trans x.property⟩, hy.lt⟩

/-- Every noninitial block has type `ℤ`. -/
def noninitialIso (b : NoninitialBlocks I) : Block b.val ≃o ℤ := by
  let A := Block b.val
  letI : NoMaxOrder A := blockNoMax _
  letI : NoMinOrder A := blockNoMin predExists b
  letI : SuccOrder A := LinearLocallyFiniteOrder.succOrder A
  letI : PredOrder A := LinearLocallyFiniteOrder.predOrder A
  exact orderIsoIntOfLinearSuccPredArch

/-- The first block, followed by the integer blocks in quotient order. -/
abbrev OrderSum (I : Type*) [LinearOrder I] [OrderBot I] :=
  ℕ ⊕ₗ (NoninitialBlocks I ×ₗ ℤ)

private def fromSum : OrderSum I → I :=
  fun p => match ofLex p with
    | .inl n => (initialIso.symm n).val
    | .inr z => ((noninitialIso predExists (ofLex z).1).symm (ofLex z).2).val

omit predExists [OrderBot I] [NoMaxOrder I] [SuccOrder I] in
private theorem lt_of_block_lt {b c : BlockOrder I} (h : b < c) (x : Block b) (y : Block c) :
    x.val < y.val := by
  have hxy : blockOf x.val < blockOf y.val := by
    rw [x.property, y.property]
    exact h
  exact (blockOf_lt_iff.mp hxy).1

private theorem fromSum_strictMono : StrictMono (fromSum predExists) := by
  intro p q hpq
  obtain ⟨p, rfl⟩ := toLex.surjective p
  obtain ⟨q, rfl⟩ := toLex.surjective q
  rcases p with p | p <;> rcases q with q | q
  · let e : ℕ ≃o Block (blockOf (⊥ : I)) := initialIso.symm
    have h : e p < e q := e.lt_iff_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp hpq)
    exact h
  · exact lt_of_block_lt (ofLex q).1.property _ _
  · cases (Sum.Lex.toLex_lt_toLex.mp hpq)
  · have hp := Sum.Lex.inr_lt_inr_iff.mp hpq
    rcases Prod.Lex.lt_iff.mp hp with hlt | ⟨he, hz⟩
    · exact lt_of_block_lt hlt _ _
    · change ((noninitialIso predExists (ofLex p).1).symm (ofLex p).2).val <
        ((noninitialIso predExists (ofLex q).1).symm (ofLex q).2).val
      rw [← he]
      let e := noninitialIso predExists (ofLex p).1
      have h : e.symm (ofLex p).2 < e.symm (ofLex q).2 := e.symm.strictMono hz
      exact h

private theorem fromSum_surjective : Surjective (fromSum predExists) := by
  intro x
  by_cases h : blockOf x = blockOf (⊥ : I)
  · let a : Block (blockOf (⊥ : I)) := ⟨x, h⟩
    exact ⟨Sum.inlₗ (initialIso a), congrArg Subtype.val (initialIso.symm_apply_apply a)⟩
  · let b : NoninitialBlocks I :=
      ⟨blockOf x, (blockOf_monotone (bot_le : (⊥ : I) ≤ x)).lt_of_ne (Ne.symm h)⟩
    let a : Block b.val := ⟨x, rfl⟩
    exact ⟨Sum.inrₗ (toLex (b, noninitialIso predExists b a)),
      congrArg Subtype.val ((noninitialIso predExists b).symm_apply_apply a)⟩

/-- The order isomorphism implementing the decomposition into convex blocks. -/
def decomposition : I ≃o OrderSum I :=
  (show OrderSum I ≃o I from
    { toEquiv := Equiv.ofBijective (fromSum predExists)
        ⟨(fromSum_strictMono predExists).injective, fromSum_surjective predExists⟩
      map_rel_iff' := (fromSum_strictMono predExists).le_iff_le }).symm

theorem decomposition_symm_inl_block (n : ℕ) :
    blockOf ((decomposition predExists).symm (Sum.inlₗ n)) = blockOf (⊥ : I) :=
  (initialIso.symm n).property

theorem decomposition_symm_inr_block (b : NoninitialBlocks I) (z : ℤ) :
    blockOf ((decomposition predExists).symm (Sum.inrₗ (toLex (b, z)))) = b.val :=
  ((noninitialIso predExists b).symm z).property

end Discrete

/-- The manuscript's decomposition, deriving the order instances and immediate predecessors
from the complete theory of `(ℕ,<)`. Countability of the noninitial block order is inherited
whenever the original order is countable. -/
def decomposition_modelsNat {J : Type*} [LinearOrder J] (h : OrderPresentation.ModelsNat J) :
    letI := OrderPresentation.orderBotOfModelsNat h
    J ≃o OrderSum J := by
  letI := OrderPresentation.orderBotOfModelsNat h
  letI := OrderPresentation.noMaxOfModelsNat h
  letI := OrderPresentation.succOrderOfModelsNat h
  exact decomposition fun _ ha => OrderPresentation.exists_predecessor h ha

end
end YTheoryNIP.IndexBlocks
