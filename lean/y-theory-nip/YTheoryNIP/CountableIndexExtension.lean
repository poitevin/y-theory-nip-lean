import YTheoryNIP.ScatteredOrders
import Mathlib.Order.UpperLower.CompleteLattice

/-! A common countable extension of a countable index order with countably many block cuts. -/

namespace YTheoryNIP.CountableIndexExtension

open ElementaryCoordinateEmbedding IndexBlocks SpectrumOrders OrderBlockAutomorphisms
open IndexEmbeddingBlocks OrderPresentation Set
noncomputable section

variable {B C : Type} [LinearOrder B] [LinearOrder C]

abbrev BlockEnvelope (B : Type) [LinearOrder B] := LowerSet B ×ₗ ℚ

private def cut (f : B ↪o C) (c : C) : LowerSet B where
  carrier := {b | f b < c}
  lower' := fun _ _ h hb => (f.monotone h).trans_lt hb

private theorem cut_mono (f : B ↪o C) : Monotone (cut f) :=
  fun _ _ h _ hb => hb.trans_le h

private def canonicalBlock (B : Type) [LinearOrder B] : B ↪o BlockEnvelope B :=
  OrderEmbedding.ofStrictMono (fun b => toLex (cut ((OrderIso.refl B).toOrderEmbedding) b, 0)) (by
    intro a b hab
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    apply lt_of_le_of_ne (cut_mono ((OrderIso.refl B).toOrderEmbedding) hab.le)
    intro he
    have h : a ∈ cut ((OrderIso.refl B).toOrderEmbedding) b := hab
    rw [← he] at h
    exact (lt_irrefl a) h)

variable (f : B ↪o C)

private abbrev NewFiber (L : LowerSet B) := {c : C // cut f c = L ∧ c ∉ range f}

variable [Countable C]

private def fiberMap (L : LowerSet B) : NewFiber f L ↪o Set.Iio (0 : ℚ) := by
  letI : DenselyOrdered (Set.Iio (0 : ℚ)) := ⟨by
    intro a b hab
    obtain ⟨q,hqa,hqb⟩ := exists_between (show a.val < b.val from hab)
    exact ⟨⟨q,hqb.trans b.property⟩,hqa,hqb⟩⟩
  letI : Nontrivial (Set.Iio (0 : ℚ)) :=
    ⟨⟨⟨-1,by norm_num⟩,⟨-2,by norm_num⟩,by decide⟩⟩
  exact Classical.choice (Order.embedding_from_countable_to_dense _ _)

private theorem fiberMap_congr (c : C) {L : LowerSet B} (h : cut f c = L) (hc : c ∉ range f) :
    (fiberMap f (cut f c) ⟨c,rfl,hc⟩).val = (fiberMap f L ⟨c,h,hc⟩).val := by
  cases h
  rfl

private def slot (c : C) : ℚ := by
  classical
  exact if h : c ∈ range f then 0 else (fiberMap f (cut f c) ⟨c,rfl,h⟩).val

/-- Every countable order extending the base embeds over it into the order
of cuts with a rational fiber at each cut. -/
def extendBlocks : C ↪o BlockEnvelope B :=
  OrderEmbedding.ofStrictMono (fun c => toLex (cut f c, slot f c)) (by
    classical
    intro a b hab
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hcut : cut f a = cut f b
    · right
      refine ⟨hcut,?_⟩
      have ha : a ∉ range f := by
        rintro ⟨i,rfl⟩
        have hh : i ∈ cut f b := hab
        rw [← hcut] at hh
        exact (lt_irrefl _) hh
      change slot f a < slot f b
      by_cases hb : b ∈ range f
      · rw [slot, slot, dif_neg ha, dif_pos hb]
        exact (fiberMap f _ ⟨a,rfl,ha⟩).property
      · rw [slot, slot, dif_neg ha, dif_neg hb]
        rw [fiberMap_congr f b hcut.symm hb]
        exact (fiberMap f (cut f a)).strictMono (show (⟨a,rfl,ha⟩ : NewFiber f (cut f a)) <
          ⟨b,hcut.symm,hb⟩ from hab)
    · exact Or.inl (lt_of_le_of_ne (cut_mono f hab.le) hcut))

theorem extendBlocks_apply (b : B) : extendBlocks f (f b) = canonicalBlock B b := by
  have hc : cut f (f b) = cut ((OrderIso.refl B).toOrderEmbedding) b := by
    ext x
    exact f.lt_iff_lt
  change toLex (cut f (f b), slot f (f b)) = toLex (cut ((OrderIso.refl B).toOrderEmbedding) b,0)
  rw [hc, slot, dif_pos (mem_range_self b)]

section Index

variable {I J : Type} [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J]

abbrev Envelope (I : Type) [LinearOrder I] [OrderBot I] :=
  SumOrder (BlockEnvelope (NoninitialBlocks I))

def canonical (hI : ModelsNat I) : ElementaryOrderMap I (Envelope I) :=
  cor_index_embeddings hI (sum_modelsNat _) ⟨(canonicalBlock _).trans
    (blockOrderOfSum _).toOrderEmbedding, fun _ => 0⟩

variable [Countable J]

/-- A countable elementary extension factors through the same index envelope
over the fixed base. Its Hilbert coordinates can therefore be relabelled
without changing the base labels. -/
theorem exists_factor (hI : ModelsNat I) (hJ : ModelsNat J) (f : ElementaryOrderMap I J) :
    ∃ g : ElementaryOrderMap J (Envelope I), ∀ i, g (f i) = canonical hI i := by
  classical
  let d := (cor_index_embeddings hI hJ).symm f
  let a (c : NoninitialBlocks J) : ℤ :=
    if h : c ∈ range d.blocks then -d.shift (Classical.choose h) else 0
  let gdata : BlockMap (NoninitialBlocks J) (NoninitialBlocks (Envelope I)) :=
    ⟨(extendBlocks d.blocks).trans (blockOrderOfSum _).toOrderEmbedding,a⟩
  let hU : ModelsNat (Envelope I) := sum_modelsNat _
  let g := cor_index_embeddings hJ hU gdata
  refine ⟨g,fun i => ?_⟩
  have he : cor_index_embeddings hI hJ d = f := (cor_index_embeddings hI hJ).apply_symm_apply f
  rw [← he]
  obtain ⟨x,rfl⟩ := (coordinates hI).symm.surjective i
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl n =>
    rw [apply_initial]
    exact (apply_initial hJ hU gdata n).trans
      (apply_initial hI hU (⟨(canonicalBlock _).trans (blockOrderOfSum _).toOrderEmbedding,fun _ => 0⟩) n).symm
  | inr q =>
    obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective q
    change g (cor_index_embeddings hI hJ d ((coordinates hI).symm (atBlock _ b z))) =
      canonical hI ((coordinates hI).symm (atBlock _ b z))
    rw [apply_block]
    refine (apply_block hJ hU gdata (d.blocks b) (z+d.shift b)).trans ?_
    rw [canonical, apply_block]
    change (coordinates hU).symm (atBlock _ (blockOrderOfSum _ (extendBlocks d.blocks (d.blocks b)))
      (z + d.shift b + a (d.blocks b))) =
      (coordinates hU).symm (atBlock _ (blockOrderOfSum _ (canonicalBlock _ b)) (z + 0))
    have ha : a (d.blocks b) = -d.shift b := by
      let hb : d.blocks b ∈ range d.blocks := mem_range_self b
      change (if h : d.blocks b ∈ range d.blocks then -d.shift (Classical.choose h) else 0) = _
      rw [dif_pos hb, d.blocks.injective (Classical.choose_spec hb)]
    rw [extendBlocks_apply,ha,add_neg_cancel_right,add_zero]

end Index
end
end YTheoryNIP.CountableIndexExtension
