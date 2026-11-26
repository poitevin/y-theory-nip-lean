import YTheoryNIP.IndexBlocks
import YTheoryNIP.DiscreteOrderTheory
import Mathlib.Data.Int.Interval

/-! Realizing a countable order as the noninitial block order of a model of the natural order. -/

namespace YTheoryNIP.SpectrumOrders

open IndexBlocks Function Set Order
open Sum.Lex Prod.Lex

noncomputable section

section Transport

variable {A B : Type*} [LinearOrder A] [LinearOrder B] (e : A ≃o B)

theorem related_map_iff (x y : A) : Related (e x) (e y) ↔ Related x y := by
  have himage : e '' uIcc x y = uIcc (e x) (e y) := by
    apply Subset.antisymm (e.monotone.image_uIcc_subset)
    intro z hz
    have h := e.symm.monotone.mapsTo_uIcc hz
    rw [e.symm_apply_apply, e.symm_apply_apply] at h
    exact ⟨e.symm z, h, e.apply_symm_apply z⟩
  unfold Related
  rw [← himage, Set.finite_image_iff e.injective.injOn]

/-- Order isomorphisms preserve the finite-interval quotient and its order. -/
def blockOrderCongr : BlockOrder A ≃o BlockOrder B := by
  let f : BlockOrder A ≃ BlockOrder B := Quotient.congr e.toEquiv (fun a b => (related_map_iff e a b).symm)
  have hlt (x y : BlockOrder A) : f x < f y ↔ x < y := by
    obtain ⟨a, rfl⟩ := blockOf_surjective x
    obtain ⟨b, rfl⟩ := blockOf_surjective y
    change blockOf (e a) < blockOf (e b) ↔ blockOf a < blockOf b
    rw [blockOf_lt_iff, blockOf_lt_iff, related_map_iff, e.lt_iff_lt]
  exact { toEquiv := f
          map_rel_iff' := fun {a b} => not_lt.symm.trans ((not_congr (hlt b a)).trans not_lt) }

theorem blockOrderCongr_apply (a : A) : blockOrderCongr e (blockOf a) = blockOf (e a) := rfl

def blockCongr (b : BlockOrder A) : Block b ≃o Block (blockOrderCongr e b) where
  toEquiv := e.toEquiv.subtypeEquiv (fun x => by
    change blockOf x = b ↔ blockOf (e x) = blockOrderCongr e b
    rw [← blockOrderCongr_apply, (blockOrderCongr e).injective.eq_iff])
  map_rel_iff' := e.le_iff_le

def noninitialBlocksCongr [OrderBot A] [OrderBot B] :
    NoninitialBlocks A ≃o NoninitialBlocks B where
  toEquiv := (blockOrderCongr e).toEquiv.subtypeEquiv (fun b => by
    change blockOf (⊥ : A) < b ↔ blockOf (⊥ : B) < blockOrderCongr e b
    rw [← e.map_bot, ← blockOrderCongr_apply, (blockOrderCongr e).lt_iff_lt])
  map_rel_iff' := (blockOrderCongr e).le_iff_le

end Transport

section Sum

variable (B : Type*) [LinearOrder B]

/-- The manuscript's order `I_B`. -/
abbrev SumOrder := ℕ ⊕ₗ (B ×ₗ ℤ)

private abbrev left (n : ℕ) : SumOrder B := Sum.inlₗ n
private abbrev right (b : B) (z : ℤ) : SumOrder B := Sum.inrₗ (toLex (b, z))

instance sumOrderBot : OrderBot (SumOrder B) where
  bot := left B 0
  bot_le x := by
    obtain ⟨x, rfl⟩ := toLex.surjective x
    cases x with
    | inl n => exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
    | inr p => exact Sum.Lex.inl_le_inr _ _

private def next (x : SumOrder B) : SumOrder B :=
  match ofLex x with
  | .inl n => left B (n + 1)
  | .inr p => right B (ofLex p).1 ((ofLex p).2 + 1)

private theorem cover_next (x : SumOrder B) : x ⋖ next B x := by
  obtain ⟨x, rfl⟩ := toLex.surjective x
  cases x with
  | inl n =>
    change left B n ⋖ left B (n + 1)
    refine ⟨Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _), ?_⟩
    intro y h₁ h₂
    obtain ⟨y, rfl⟩ := toLex.surjective y
    cases y with
    | inl m =>
      exact (not_lt_of_ge (Nat.succ_le_of_lt (Sum.Lex.inl_lt_inl_iff.mp h₁)))
        (Sum.Lex.inl_lt_inl_iff.mp h₂)
    | inr p => exact Sum.Lex.not_inr_lt_inl h₂
  | inr p =>
    obtain ⟨⟨b, z⟩, rfl⟩ := toLex.surjective p
    change right B b z ⋖ right B b (z + 1)
    refine ⟨Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩)), ?_⟩
    intro y h₁ h₂
    obtain ⟨y, rfl⟩ := toLex.surjective y
    cases y with
    | inl n => exact Sum.Lex.not_inr_lt_inl h₁
    | inr p =>
      obtain ⟨⟨c, w⟩, rfl⟩ := toLex.surjective p
      rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp h₁) with hbc | ⟨rfl, hzw⟩
      · rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp h₂) with hcb | ⟨hcb, _⟩
        · exact hbc.not_gt hcb
        · exact hbc.ne hcb.symm
      · rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp h₂) with hbb | ⟨_, hwz⟩
        · exact (lt_irrefl _ hbb).elim
        · omega

instance sumNoMax : NoMaxOrder (SumOrder B) :=
  ⟨fun x => ⟨next B x, (cover_next B x).lt⟩⟩

instance sumSuccOrder : SuccOrder (SumOrder B) where
  succ := next B
  le_succ x := (cover_next B x).le
  max_of_succ_le h := ((cover_next B _).lt.not_ge h).elim
  succ_le_of_lt h := le_of_not_gt (fun hy => (cover_next B _).2 h hy)

theorem sum_modelsNat : OrderPresentation.ModelsNat (SumOrder B) := by
  apply DiscreteOrderTheory.modelsNat_of_discrete
  intro x hx
  obtain ⟨x, rfl⟩ := toLex.surjective x
  cases x with
  | inl n =>
    cases n with
    | zero => exact (lt_irrefl _ hx).elim
    | succ n => exact ⟨left B n, rfl⟩
  | inr p =>
    obtain ⟨⟨b, z⟩, rfl⟩ := toLex.surjective p
    refine ⟨right B b (z - 1), ?_⟩
    change right B b (z - 1 + 1) = right B b z
    exact congrArg (right B b) (by omega)

private def key (x : SumOrder B) : Option B :=
  match ofLex x with
  | .inl _ => none
  | .inr p => some (ofLex p).1

omit [LinearOrder B] in
private theorem key_next (x : SumOrder B) : key B (next B x) = key B x := by
  obtain ⟨x, rfl⟩ := toLex.surjective x
  cases x <;> rfl

private theorem related_key {x y : SumOrder B} (h : Related x y) : key B x = key B y := by
  have edge {a b : SumOrder B} (h : a ⋖ b) : key B a = key B b := by
    rw [← h.succ_eq]
    exact (key_next B a).symm
  have hp := related_iff_steps.mp h
  clear h
  induction hp with
  | refl => rfl
  | tail _ ht ih => exact ih.trans (ht.elim edge (fun h => (edge h).symm))

private theorem left_related (n m : ℕ) : Related (left B n) (left B m) := by
  wlog h : n ≤ m generalizing n m
  · exact related_equivalence.symm (this m n (le_of_not_ge h))
  have h' : left B n ≤ left B m := Sum.Lex.inl_le_inl_iff.mpr h
  letI : Lattice (SumOrder B) :=
    (@instDistribLatticeOfLinearOrder (SumOrder B) inferInstance).toLattice
  rw [Related, Set.uIcc_of_le h']
  apply ((Set.finite_Icc n m).image (left B)).subset
  intro x hx
  obtain ⟨x, rfl⟩ := toLex.surjective x
  cases x with
  | inl k => exact ⟨k, ⟨Sum.Lex.inl_le_inl_iff.mp hx.1, Sum.Lex.inl_le_inl_iff.mp hx.2⟩, rfl⟩
  | inr p => exact (Sum.Lex.not_inr_le_inl hx.2).elim

private theorem right_related (b : B) (z w : ℤ) : Related (right B b z) (right B b w) := by
  wlog h : z ≤ w generalizing z w
  · exact related_equivalence.symm (this w z (le_of_not_ge h))
  have h' : right B b z ≤ right B b w :=
    Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩))
  letI : Lattice (SumOrder B) :=
    (@instDistribLatticeOfLinearOrder (SumOrder B) inferInstance).toLattice
  rw [Related, Set.uIcc_of_le h']
  apply ((Set.finite_Icc z w).image (right B b)).subset
  intro x hx
  obtain ⟨x, rfl⟩ := toLex.surjective x
  cases x with
  | inl k => exact (Sum.Lex.not_inr_le_inl hx.1).elim
  | inr p =>
    obtain ⟨⟨c,t⟩, rfl⟩ := toLex.surjective p
    rcases Prod.Lex.toLex_le_toLex.mp (Sum.Lex.inr_le_inr_iff.mp hx.1) with hbc | ⟨rfl, hzt⟩
    · rcases Prod.Lex.toLex_le_toLex.mp (Sum.Lex.inr_le_inr_iff.mp hx.2) with hcb | ⟨hcb, _⟩
      · exact (hbc.not_gt hcb).elim
      · exact (hbc.ne hcb.symm).elim
    · rcases Prod.Lex.toLex_le_toLex.mp (Sum.Lex.inr_le_inr_iff.mp hx.2) with hbb | ⟨_, htw⟩
      · exact (lt_irrefl _ hbb).elim
      · exact ⟨t, ⟨hzt, htw⟩, rfl⟩

/-- The noninitial blocks of `I_B` recover `B`. -/
def blockOrderOfSum : B ≃o NoninitialBlocks (SumOrder B) := by
  let f (b : B) : NoninitialBlocks (SumOrder B) :=
    ⟨blockOf (right B b 0), blockOf_lt_iff.mpr
      ⟨Sum.Lex.inl_lt_inr _ _, fun h => by
        have he : (none : Option B) = some b := related_key B h
        cases he⟩⟩
  have hm : StrictMono f := by
    intro b c h
    exact blockOf_lt_iff.mpr ⟨Sum.Lex.inr_lt_inr_iff.mpr
      (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)),
      fun hr => h.ne (Option.some.inj (related_key B hr))⟩
  have hs : Surjective f := by
    intro b
    obtain ⟨x, hx⟩ := blockOf_surjective b.val
    obtain ⟨x, rfl⟩ := toLex.surjective x
    cases x with
    | inl n =>
      have h : blockOf (⊥ : SumOrder B) = b.val := (blockOf_eq_iff.mpr (left_related B 0 n)).trans hx
      exact (b.property.ne h).elim
    | inr p =>
      obtain ⟨⟨c,t⟩, rfl⟩ := toLex.surjective p
      exact ⟨c, Subtype.ext ((blockOf_eq_iff.mpr (right_related B c 0 t)).trans hx)⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hm.injective, hs⟩
          map_rel_iff' := hm.le_iff_le }

/-- Every integer coordinate over `b` lies in the block labelled by `b`. -/
theorem blockOf_right (b : B) (z : ℤ) :
    blockOf (Sum.inrₗ (toLex (b,z)) : SumOrder B) = (blockOrderOfSum B b).val :=
  blockOf_eq_iff.mpr (right_related B b z 0)


end Sum

end
end YTheoryNIP.SpectrumOrders
