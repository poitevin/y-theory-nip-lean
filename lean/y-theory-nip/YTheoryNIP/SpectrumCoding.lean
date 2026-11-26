import YTheoryNIP.SpectrumOrders
import Mathlib.Data.Sigma.Order
import Mathlib.Algebra.Order.Field.Rat

/-! Coding subsets of the naturals by the ordered sizes of finite blocks. -/

namespace YTheoryNIP.SpectrumCoding

open IndexBlocks SpectrumOrders Set Function Cardinal
open Sum.Lex Sigma.Lex
open scoped Cardinal

noncomputable section

variable (A : Set ℕ)

/-- The size of the finite chain in position `n`. -/
def chainSize (n : ℕ) : ℕ := by
  classical
  exact if n ∈ A then 2 else 3

private theorem size_ge_two (n : ℕ) : 2 ≤ chainSize A n := by
  unfold chainSize
  split <;> omega

private abbrev Fiber (n : ℕ) := Fin (chainSize A n) ⊕ₗ ℚ

/-- The lexicographic sum of a finite chain followed by the rationals at each position. -/
abbrev CodeOrder := Σₗ n, Fiber A n

private abbrev chain (n : ℕ) (i : Fin (chainSize A n)) : CodeOrder A := ⟨n, Sum.inlₗ i⟩
private abbrev rational (n : ℕ) (q : ℚ) : CodeOrder A := ⟨n, Sum.inrₗ q⟩

instance codeCountable : Countable (CodeOrder A) := by
  letI (n : ℕ) : Countable (Fiber A n) :=
    inferInstanceAs (Countable (Fin (chainSize A n) ⊕ ℚ))
  exact inferInstanceAs (Countable (Σ n, Fiber A n))

private theorem row_mono : Monotone (fun x : CodeOrder A => x.1) := by
  intro x y h
  rcases Sigma.Lex.le_def.mp h with hl | ⟨he, _⟩
  · exact hl.le
  · exact he.le

private theorem row_lt {n m : ℕ} (h : n < m) (i : Fiber A n) (j : Fiber A m) :
    toLex (⟨n, i⟩ : Σ k, Fiber A k) < toLex ⟨m, j⟩ :=
  Sigma.Lex.left _ _ h

private theorem tag_lt {n : ℕ} {i j : Fiber A n} (h : i < j) :
    toLex (⟨n, i⟩ : Σ k, Fiber A k) < toLex ⟨n, j⟩ :=
  Sigma.Lex.right _ _ h

private theorem tag_le_iff {n : ℕ} {i j : Fiber A n} :
    toLex (⟨n, i⟩ : Σ k, Fiber A k) ≤ toLex ⟨n, j⟩ ↔ i ≤ j := by
  constructor
  · intro h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨he, hle⟩
    · exact (lt_irrefl _ hlt).elim
    · have hr : he = rfl := Subsingleton.elim _ _
      simpa only [hr] using hle
  · exact fun h => Sigma.Lex.right _ _ h

private theorem tag_lt_iff {n : ℕ} {i j : Fiber A n} :
    toLex (⟨n, i⟩ : Σ k, Fiber A k) < toLex ⟨n, j⟩ ↔ i < j :=
  lt_iff_not_ge.trans ((not_congr (tag_le_iff A)).trans lt_iff_not_ge.symm)

private def key (p : CodeOrder A) : ℕ × Option ℚ :=
  (p.1, (ofLex p.2).elim (fun _ => none) some)

private theorem cover_key {p q : CodeOrder A} (h : p ⋖ q) : key A p = key A q := by
  obtain ⟨n, i⟩ := p
  obtain ⟨m, j⟩ := q
  rcases (row_mono A h.le).lt_or_eq with hnm | hnm
  · exfalso
    obtain ⟨i, rfl⟩ := toLex.surjective i
    cases i with
    | inl i =>
      exact h.2 (tag_lt A (Sum.Lex.inl_lt_inr i 0)) (row_lt A hnm _ _)
    | inr r =>
      exact h.2 (tag_lt A (Sum.Lex.inr_lt_inr_iff.mpr (lt_add_one r))) (row_lt A hnm _ _)
  · change n = m at hnm
    subst m
    obtain ⟨i, rfl⟩ := toLex.surjective i
    obtain ⟨j, rfl⟩ := toLex.surjective j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr r =>
        exfalso
        exact h.2 (tag_lt A (Sum.Lex.inl_lt_inr i (r - 1)))
          (tag_lt A (Sum.Lex.inr_lt_inr_iff.mpr (sub_one_lt r)))
    | inr r =>
      cases j with
      | inl j => exact (Sum.Lex.not_inr_lt_inl ((tag_lt_iff A).mp h.lt)).elim
      | inr s =>
        obtain ⟨q, hq, hq'⟩ := exists_between (Sum.Lex.inr_lt_inr_iff.mp ((tag_lt_iff A).mp h.lt))
        exact (h.2 (tag_lt A (Sum.Lex.inr_lt_inr_iff.mpr hq))
          (tag_lt A (Sum.Lex.inr_lt_inr_iff.mpr hq'))).elim

private theorem related_key {p q : CodeOrder A} (h : Related p q) : key A p = key A q := by
  have hp := related_iff_steps.mp h
  clear h
  induction hp with
  | refl => rfl
  | tail _ ht ih => exact ih.trans (ht.elim (cover_key A) (fun h => (cover_key A h).symm))

private theorem chain_related (n : ℕ) (i j : Fin (chainSize A n)) :
    Related (chain A n i) (chain A n j) := by
  wlog h : i ≤ j generalizing i j
  · exact related_equivalence.symm (this j i (le_of_not_ge h))
  have hij : chain A n i ≤ chain A n j :=
    (tag_le_iff A).mpr (Sum.Lex.inl_le_inl_iff.mpr h)
  rw [Related, Set.uIcc_of_le hij]
  apply ((finite_univ : (Set.univ : Set (Fin (chainSize A n))).Finite).image (chain A n)).subset
  intro p hp
  obtain ⟨m, t⟩ := p
  have hl : n ≤ m := row_mono A hp.1
  have hr : m ≤ n := row_mono A hp.2
  have he : m = n := hr.antisymm hl
  subst m
  obtain ⟨t, rfl⟩ := toLex.surjective t
  cases t with
  | inl k => exact ⟨k, mem_univ _, rfl⟩
  | inr q => exact (Sum.Lex.not_inr_le_inl ((tag_le_iff A).mp hp.2)).elim

private def firstPoint (n : ℕ) : CodeOrder A :=
  chain A n ⟨0, by have := size_ge_two A n; omega⟩

private theorem key_first (n : ℕ) : key A (firstPoint A n) = (n, none) := rfl

private def chainClass (n : ℕ) : BlockOrder (CodeOrder A) := blockOf (firstPoint A n)

private theorem chain_in_class (n : ℕ) (i : Fin (chainSize A n)) :
    blockOf (chain A n i) = chainClass A n :=
  blockOf_eq_iff.mpr (chain_related A n i _)

private theorem key_rat_unique (n : ℕ) (r : ℚ) {x : CodeOrder A} (hx : key A x = (n, some r)) :
    x = rational A n r := by
  obtain ⟨m, t⟩ := x
  have he : m = n := congrArg Prod.fst hx
  subst m
  obtain ⟨t, rfl⟩ := toLex.surjective t
  cases t with
  | inl i =>
    have h : (none : Option ℚ) = some r := congrArg Prod.snd hx
    cases h
  | inr q =>
    have h : some q = some r := congrArg Prod.snd hx
    cases Option.some.inj h
    rfl

private def chainEquiv (n : ℕ) : Fin (chainSize A n) ≃ Block (chainClass A n) := by
  let f (i : Fin (chainSize A n)) : Block (chainClass A n) := ⟨chain A n i, chain_in_class A n i⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he : chain A n i = chain A n j := congrArg Subtype.val h
    cases he
    rfl
  · rintro ⟨x, hx⟩
    have hr := related_key A (blockOf_eq_iff.mp hx)
    rw [key_first] at hr
    obtain ⟨m, t⟩ := x
    have he : m = n := congrArg Prod.fst hr
    subst m
    obtain ⟨t, rfl⟩ := toLex.surjective t
    cases t with
    | inl i => exact ⟨i, rfl⟩
    | inr q =>
      have h : some q = (none : Option ℚ) := congrArg Prod.snd hr
      cases h

private theorem chain_nontrivial (n : ℕ) : Nontrivial (Block (chainClass A n)) := by
  have h := size_ge_two A n
  let a : Fin (chainSize A n) := ⟨0, by omega⟩
  let b : Fin (chainSize A n) := ⟨1, by omega⟩
  have hab : a ≠ b := by intro he; have h := congrArg Fin.val he; contradiction
  exact ⟨⟨chainEquiv A n a, chainEquiv A n b, fun he => hab ((chainEquiv A n).injective he)⟩⟩

/-- The ordered set of nonsingleton classes. -/
abbrev Marked := {b : BlockOrder (CodeOrder A) // Nontrivial (Block b)}

private def markedAt (n : ℕ) : Marked A := ⟨chainClass A n, chain_nontrivial A n⟩

private theorem markedAt_surjective : Surjective (markedAt A) := by
  intro b
  obtain ⟨x, hx⟩ := blockOf_surjective b.val
  obtain ⟨n, t⟩ := x
  obtain ⟨t, rfl⟩ := toLex.surjective t
  cases t with
  | inl i =>
    exact ⟨n, Subtype.ext ((chain_in_class A n i).symm.trans hx)⟩
  | inr q =>
    exfalso
    obtain ⟨x, y, hxy⟩ := b.property.exists_pair_ne
    have hx' : x.val = rational A n q :=
      key_rat_unique A n q (related_key A (blockOf_eq_iff.mp (x.property.trans hx.symm)))
    have hy' : y.val = rational A n q :=
      key_rat_unique A n q (related_key A (blockOf_eq_iff.mp (y.property.trans hx.symm)))
    exact hxy (Subtype.ext (hx'.trans hy'.symm))

/-- The nonsingleton classes occur in order type `ω`. -/
def markedOrderIso : ℕ ≃o Marked A := by
  have hm : StrictMono (markedAt A) := by
    intro n m h
    exact blockOf_lt_iff.mpr ⟨row_lt A h _ _, fun hr => h.ne (congrArg Prod.fst (related_key A hr))⟩
  exact { toEquiv := Equiv.ofBijective (markedAt A) ⟨hm.injective, markedAt_surjective A⟩
          map_rel_iff' := hm.le_iff_le }

/-- The ordered nonsingleton class at position `n` has its prescribed size. -/
theorem markedBlockSize (n : ℕ) :
    #(Block (markedOrderIso A n).val) = (chainSize A n : Cardinal) :=
  (Cardinal.mk_congr (chainEquiv A n)).symm.trans (Cardinal.mk_fin _)

private def markedCongr {D : Set ℕ} (e : CodeOrder A ≃o CodeOrder D) :
    Marked A ≃o Marked D where
  toEquiv := (blockOrderCongr e).toEquiv.subtypeEquiv fun b =>
    (blockCongr e b).toEquiv.nontrivial_congr
  map_rel_iff' := (blockOrderCongr e).le_iff_le

private theorem nat_iso_fixed (e : ℕ ≃o ℕ) (n : ℕ) : e n = n := by
  induction n with
  | zero => exact e.map_bot
  | succ n ih =>
    change e (Order.succ n) = Order.succ n
    rw [e.map_succ, ih]

/-- The sizes of the ordered nonsingleton classes recover the subset used to define the code. -/
theorem subset_eq_of_orderIso {D : Set ℕ} (e : CodeOrder A ≃o CodeOrder D) : A = D := by
  ext n
  let g := ((markedOrderIso A).trans (markedCongr A e)).trans (markedOrderIso D).symm
  have hg := congrArg (markedOrderIso D) (nat_iso_fixed g n)
  have hmark : blockOrderCongr e (chainClass A n) = chainClass D n := by
    have hm : markedCongr A e (markedOrderIso A n) = markedOrderIso D n := by
      change (markedOrderIso D) ((markedOrderIso D).symm
        (markedCongr A e (markedOrderIso A n))) = _ at hg
      rwa [OrderIso.apply_symm_apply] at hg
    exact congrArg Subtype.val hm
  have hcard := Cardinal.mk_congr (blockCongr e (chainClass A n)).toEquiv
  rw [hmark, ← Cardinal.mk_congr (chainEquiv A n), ← Cardinal.mk_congr (chainEquiv D n),
    Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_inj] at hcard
  by_cases ha : n ∈ A <;> by_cases hd : n ∈ D <;> simp_all [chainSize]

end
end YTheoryNIP.SpectrumCoding
