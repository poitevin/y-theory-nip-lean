import YTheoryNIP.IndexEmbeddings
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Analysis.Real.Cardinality

/-! Countable cuts and scatteredness of the block order. -/

namespace YTheoryNIP.ScatteredOrders

open Set Function IndexBlocks
noncomputable section

def Scattered (B : Type*) [LinearOrder B] : Prop := IsEmpty (ℚ ↪o B)

variable {B : Type*} [LinearOrder B]

/-- A rational copy gives distinct initial segments for all real cuts. -/
def realCuts (e : ℚ ↪o B) (t : ℝ) : LowerSet B where
  carrier := {b | ∃ r : ℚ, (r : ℝ) < t ∧ b ≤ e r}
  lower' := fun _ _ h ⟨r,hr,hb⟩ => ⟨r,hr,h.trans hb⟩

theorem mem_realCuts (e : ℚ ↪o B) (t : ℝ) (r : ℚ) :
    e r ∈ realCuts e t ↔ (r : ℝ) < t := by
  change (∃ q : ℚ, (q : ℝ) < t ∧ e r ≤ e q) ↔ _
  exact ⟨fun ⟨q,hq,hr⟩ => (Rat.cast_le.mpr (e.le_iff_le.mp hr)).trans_lt hq,
    fun h => ⟨r,h,le_rfl⟩⟩

theorem realCuts_injective (e : ℚ ↪o B) : Injective (realCuts e) := by
  intro x y h
  by_contra hxy
  wlog hl : x < y generalizing x y
  · exact this h.symm (Ne.symm hxy) (lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hxy))
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hl
  have hm := (mem_realCuts e y r).mpr hr'
  rw [← h] at hm
  exact hr.not_gt ((mem_realCuts e x r).mp hm)

section Split
variable [Countable B]

private structure Family where
  cuts : Set (LowerSet B)
  large : ¬ cuts.Countable

private def side (S : Family (B := B)) (b : B) (right : Bool) : Set (LowerSet B) :=
  {L ∈ S.cuts | if right then b ∈ L else b ∉ L}

private theorem split_exists (S : Family (B := B)) :
    ∃ b, ¬ (side S b false).Countable ∧ ¬ (side S b true).Countable := by
  classical
  by_contra hn
  have hs (b : B) : ∃ d : Bool, (side S b d).Countable := by
    by_cases h : (side S b false).Countable
    · exact ⟨false,h⟩
    · exact ⟨true, by_contra fun h' => hn ⟨b,h,h'⟩⟩
  choose d hd using hs
  let T := ⋃ b : B, side S b (d b)
  have hT : T.Countable := Set.countable_iUnion hd
  have hU : (S.cuts \ T).Subsingleton := by
    intro L hL K hK
    ext b
    have hnot (L : LowerSet B) (hL : L ∈ S.cuts \ T) : L ∉ side S b (d b) :=
      fun hh => hL.2 (mem_iUnion.mpr ⟨b,hh⟩)
    cases e : d b with
    | false =>
      have h₁ : b ∈ L := by
        by_contra h; exact hnot L hL (by simp [side,e,hL.1,h])
      have h₂ : b ∈ K := by
        by_contra h; exact hnot K hK (by simp [side,e,hK.1,h])
      exact iff_of_true h₁ h₂
    | true =>
      have h₁ : b ∉ L := fun h => hnot L hL (by simp [side,e,hL.1,h])
      have h₂ : b ∉ K := fun h => hnot K hK (by simp [side,e,hK.1,h])
      exact iff_of_false h₁ h₂
  apply S.large
  exact (hT.union hU.countable).mono (fun L h => by
    by_cases hL : L ∈ T
    · exact Or.inl hL
    · exact Or.inr ⟨h,hL⟩)

private def pivot (S : Family (B := B)) : B := Classical.choose (split_exists S)

private def child (S : Family (B := B)) (d : Bool) : Family (B := B) :=
  ⟨side S (pivot S) d, by
    cases d
    · exact (Classical.choose_spec (split_exists S)).1
    · exact (Classical.choose_spec (split_exists S)).2⟩

private def branch (S : Family (B := B)) : List Bool → Family (B := B)
  | [] => S
  | d :: w => branch (child S d) w

private abbrev node (S : Family (B := B)) (w : List Bool) := pivot (branch S w)

private theorem branch_subset (S : Family (B := B)) (w : List Bool) :
    (branch S w).cuts ⊆ S.cuts := by
  induction w generalizing S with
  | nil => exact Subset.rfl
  | cons d w ih =>
    exact (ih (child S d)).trans (fun _ h => h.1)

private theorem branch_append (S : Family (B := B)) (w v : List Bool) :
    branch S (w ++ v) = branch (branch S w) v := by
  induction w generalizing S with
  | nil => rfl
  | cons d w ih => exact ih (child S d)

private theorem node_left (S : Family (B := B)) (w : List Bool) :
    node S (false :: w) < pivot S := by
  let T := branch (child S false) w
  have hn : (child T true).cuts.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    exact (child T true).large (h.symm ▸ countable_empty)
  obtain ⟨L,hL⟩ := hn
  have h : L ∈ (child S false).cuts := branch_subset _ _ hL.1
  by_contra hn
  exact h.2 (L.lower' (le_of_not_gt hn) hL.2)

private theorem node_right (S : Family (B := B)) (w : List Bool) :
    pivot S < node S (true :: w) := by
  let T := branch (child S true) w
  have hn : (child T false).cuts.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    exact (child T false).large (h.symm ▸ countable_empty)
  obtain ⟨L,hL⟩ := hn
  have h : L ∈ (child S true).cuts := branch_subset _ _ hL.1
  by_contra hn
  exact hL.2 (L.lower' (le_of_not_gt hn) h.2)

private theorem node_append_left (S : Family (B := B)) (w : List Bool) :
    node S (w ++ [false]) < node S w := by
  change pivot (branch S (w ++ [false])) < _
  rw [branch_append]
  exact node_left (branch S w) []

private theorem node_append_right (S : Family (B := B)) (w : List Bool) :
    node S w < node S (w ++ [true]) := by
  change _ < pivot (branch S (w ++ [true]))
  rw [branch_append]
  exact node_right (branch S w) []

private theorem node_between (S : Family (B := B)) (w v : List Bool)
    (h : node S w < node S v) : ∃ k, node S w < node S k ∧ node S k < node S v := by
  induction w generalizing S v with
  | nil =>
    cases v with
    | nil => exact (lt_irrefl _ h).elim
    | cons d v =>
      cases d
      · exact (h.not_gt (node_left S v)).elim
      · exact ⟨true :: (v ++ [false]),node_right S _,node_append_left (child S true) v⟩
  | cons d w ih =>
    cases v with
    | nil =>
      cases d
      · exact ⟨false :: (w ++ [true]),node_append_right (child S false) w,node_left S _⟩
      · exact (h.not_gt (node_right S w)).elim
    | cons e v =>
      cases d <;> cases e
      · obtain ⟨k,hk,hk'⟩ := ih (child S false) v h
        exact ⟨false :: k,hk,hk'⟩
      · exact ⟨[],node_left S w,node_right S v⟩
      · exact (h.not_gt ((node_left S v).trans (node_right S w))).elim
      · obtain ⟨k,hk,hk'⟩ := ih (child S true) v h
        exact ⟨true :: k,hk,hk'⟩

theorem rational_copy_of_uncountable_cuts (h : ¬ Countable (LowerSet B)) :
    Nonempty (ℚ ↪o B) := by
  let S : Family (B := B) := ⟨univ,fun h' => h (countable_univ_iff.mp h')⟩
  let D := Set.range (node S)
  letI : Countable D := (Set.countable_range (node S)).to_subtype
  letI : Nonempty D := ⟨⟨node S [],mem_range_self []⟩⟩
  letI : NoMinOrder D := ⟨fun ⟨x,⟨s,hs⟩⟩ =>
    ⟨⟨node S (s ++ [false]),mem_range_self _⟩, hs ▸ node_append_left S s⟩⟩
  letI : NoMaxOrder D := ⟨fun ⟨x,⟨s,hs⟩⟩ =>
    ⟨⟨node S (s ++ [true]),mem_range_self _⟩, hs ▸ node_append_right S s⟩⟩
  letI : DenselyOrdered D := ⟨by
    rintro ⟨x,⟨s,rfl⟩⟩ ⟨y,⟨t,rfl⟩⟩ hst
    obtain ⟨w,hw,hw'⟩ := node_between S s t hst
    exact ⟨⟨node S w,mem_range_self _⟩,hw,hw'⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense ℚ D
  exact ⟨e.toOrderEmbedding.trans (OrderEmbedding.subtype _)⟩

theorem scattered_iff_countable_cuts : Scattered B ↔ Countable (LowerSet B) := by
  constructor
  · intro hs
    by_contra h
    exact hs.false (Classical.choice (rational_copy_of_uncountable_cuts h))
  · intro h
    exact ⟨fun e => not_countable ((realCuts_injective e).countable)⟩

end Split
section Blocks

variable {I : Type*} [LinearOrder I] [OrderBot I]

omit [OrderBot I] in
private theorem different_rational_blocks (e : ℚ ↪o I) {r s : ℚ} (h : r < s) :
    ¬ Related (e r) (e s) := by
  intro hr
  rw [Related, Set.uIcc_of_le (e.strictMono h).le] at hr
  have hi : e '' Set.Ioo r s ⊆ Set.Icc (e r) (e s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(e.strictMono hx.1).le,(e.strictMono hx.2).le⟩
  exact (Set.Ioo_infinite h).not_finite ((hr.subset hi).of_finite_image e.injective.injOn)

theorem scattered_blocks_iff : Scattered (NoninitialBlocks I) ↔ Scattered I := by
  constructor
  · intro h
    refine ⟨fun e => h.false (OrderEmbedding.ofStrictMono (fun r => ?_) ?_)⟩
    · refine ⟨blockOf (e r), (blockOf_monotone bot_le).lt_of_ne ?_⟩
      intro he
      have hl := blockOf_monotone (e.monotone (show r-1 ≤ r by linarith))
      rw [← he] at hl
      have hh := (hl.antisymm (blockOf_monotone (show (⊥ : I) ≤ e (r-1) from bot_le))).trans he
      exact different_rational_blocks e (show r-1 < r by linarith) (blockOf_eq_iff.mp hh)
    · intro r s hrs
      exact blockOf_lt_iff.mpr ⟨e.strictMono hrs,different_rational_blocks e hrs⟩
  · intro h
    refine ⟨fun e => ?_⟩
    choose p hp using fun r : ℚ => blockOf_surjective (e r).val
    apply h.false (OrderEmbedding.ofStrictMono p ?_)
    intro a b hab
    have hh : blockOf (p a) < blockOf (p b) := by
      rw [hp, hp]
      exact e.strictMono hab
    exact (blockOf_lt_iff.mp hh).1

end Blocks

end
end YTheoryNIP.ScatteredOrders
