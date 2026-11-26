import YTheoryNIP.IndexEmbeddingBlocks

/-! The block normal form of `cor:index-embeddings` and its Banach realization. -/

namespace YTheoryNIP.IndexEmbeddingBlocks

open IndexBlocks SpectrumOrders OrderBlockAutomorphisms
open ElementaryCoordinateEmbedding OrderPresentation NormFormula OmittedColumn
open ContinuousLogic ContinuousLogic.Examples IntrinsicFormula
open scoped FirstOrder NNReal

noncomputable section

section Coordinates

variable {I J A C : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder A] [LinearOrder C]

private def transport (e : I ≃o A) (g : J ≃o C) :
    ElementaryOrderMap A C ≃ ElementaryOrderMap I J := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  letI := structureOfOrder A
  letI := structureOfOrder C
  let e₁ := (ElementaryCellMap.orderStructureIso e).toElementaryEmbedding
  let e₂ := (ElementaryCellMap.orderStructureIso e.symm).toElementaryEmbedding
  let g₁ := (ElementaryCellMap.orderStructureIso g).toElementaryEmbedding
  let g₂ := (ElementaryCellMap.orderStructureIso g.symm).toElementaryEmbedding
  refine ⟨fun f => g₂.comp (f.comp e₁), fun f => g₁.comp (f.comp e₂), ?_, ?_⟩
  · intro f
    apply FirstOrder.Language.ElementaryEmbedding.ext
    intro a
    change g (g.symm (f (e (e.symm a)))) = f a
    rw [g.apply_symm_apply, e.apply_symm_apply]
  · intro f
    apply FirstOrder.Language.ElementaryEmbedding.ext
    intro i
    change g.symm (g (f (e.symm (e i)))) = f i
    rw [g.symm_apply_apply, e.symm_apply_apply]

private theorem transport_apply (e : I ≃o A) (g : J ≃o C) (f : ElementaryOrderMap A C) (i : I) :
    transport e g f i = g.symm (f (e i)) := rfl

end Coordinates

section OrderCriterion

variable {I J : Type*} [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J]

/-- Every elementary map carries each finite successor of the least point
to the corresponding finite successor. -/
theorem map_initial_chain [NoMaxOrder I] [SuccOrder I] [NoMaxOrder J] [SuccOrder J]
    (f : ElementaryOrderMap I J) (n : ℕ) :
    f (Order.succ^[n] (⊥ : I)) = Order.succ^[n] (⊥ : J) := by
  induction n with
  | zero => exact map_bot f
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ElementaryCellMap.map_succ, ih]

variable (hI : ModelsNat I) (hJ : ModelsNat J)

/-- The correspondence with the origins supplied by the convex-block decomposition. -/
def cor_index_embeddings :
    BlockMap (NoninitialBlocks I) (NoninitialBlocks J) ≃ ElementaryOrderMap I J :=
  splitEquiv.trans (transport (coordinates hI) (coordinates hJ))

/-- The block normal form for any family of origin coordinates in each order. -/
def cor_index_embeddings_at (oI : NoninitialBlocks I → ℤ) (oJ : NoninitialBlocks J → ℤ) :
    BlockMap (NoninitialBlocks I) (NoninitialBlocks J) ≃ ElementaryOrderMap I J :=
  splitEquiv.trans (transport (coordinatesAt hI oI) (coordinatesAt hJ oJ))

theorem at_apply_initial (oI : NoninitialBlocks I → ℤ) (oJ : NoninitialBlocks J → ℤ)
    (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J)) (n : ℕ) :
    cor_index_embeddings_at hI hJ oI oJ d ((coordinatesAt hI oI).symm (initial _ n)) =
      (coordinatesAt hJ oJ).symm (initial _ n) := by
  change transport (coordinatesAt hI oI) (coordinatesAt hJ oJ) (splitEmbedding d)
    ((coordinatesAt hI oI).symm (initial _ n)) = _
  rw [transport_apply, OrderIso.apply_symm_apply, splitEmbedding_apply, shiftedMap_initial]

theorem at_apply_block (oI : NoninitialBlocks I → ℤ) (oJ : NoninitialBlocks J → ℤ)
    (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J)) (b : NoninitialBlocks I) (z : ℤ) :
    cor_index_embeddings_at hI hJ oI oJ d ((coordinatesAt hI oI).symm (atBlock _ b z)) =
      (coordinatesAt hJ oJ).symm (atBlock _ (d.blocks b) (z + d.shift b)) := by
  change transport (coordinatesAt hI oI) (coordinatesAt hJ oJ) (splitEmbedding d)
    ((coordinatesAt hI oI).symm (atBlock _ b z)) = _
  rw [transport_apply, OrderIso.apply_symm_apply, splitEmbedding_apply, shiftedMap_atBlock]

/-- The inverse correspondence gives the displayed coordinates for an arbitrary elementary embedding. -/
theorem at_extract_block (oI : NoninitialBlocks I → ℤ) (oJ : NoninitialBlocks J → ℤ)
    (f : ElementaryOrderMap I J) (b : NoninitialBlocks I) (z : ℤ) :
    let d := (cor_index_embeddings_at hI hJ oI oJ).symm f
    f ((coordinatesAt hI oI).symm (atBlock _ b z)) =
      (coordinatesAt hJ oJ).symm (atBlock _ (d.blocks b) (z + d.shift b)) := by
  have h := at_apply_block hI hJ oI oJ ((cor_index_embeddings_at hI hJ oI oJ).symm f) b z
  rwa [Equiv.apply_symm_apply] at h

theorem apply_block (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J))
    (b : NoninitialBlocks I) (z : ℤ) :
    cor_index_embeddings hI hJ d ((coordinates hI).symm (atBlock _ b z)) =
      (coordinates hJ).symm (atBlock _ (d.blocks b) (z + d.shift b)) := by
  change transport (coordinates hI) (coordinates hJ) (splitEmbedding d)
    ((coordinates hI).symm (atBlock _ b z)) = _
  rw [transport_apply, OrderIso.apply_symm_apply, splitEmbedding_apply, shiftedMap_atBlock]

theorem apply_initial (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J)) (n : ℕ) :
    cor_index_embeddings hI hJ d ((coordinates hI).symm (initial _ n)) =
      (coordinates hJ).symm (initial _ n) := by
  change transport (coordinates hI) (coordinates hJ) (splitEmbedding d)
    ((coordinates hI).symm (initial _ n)) = _
  rw [transport_apply, OrderIso.apply_symm_apply, splitEmbedding_apply, shiftedMap_initial]

end OrderCriterion

section Banach

variable {I J : Type} [LinearOrder I] [OrderBot I] [LinearOrder J] [OrderBot J]
  (hI : ModelsNat I) (hJ : ModelsNat J)
variable [Countable I] [Countable J]

private abbrev Zero := StepThree.ZeroHilbert

private def positiveData (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J)) :
    EmbeddingNormalForm.Data I J Zero Zero :=
  ⟨cor_index_embeddings hI hJ d, ⟨1,Or.inl rfl⟩, LinearIsometry.id⟩

/-- Theorem 3.13 lifts every block map to the positive coordinate embedding
of the zero-Hilbert presentations, on the actual rational balls. -/
def banachEmbedding (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J)) :
    ElementaryEmbedding (banachModel.{0,0} (BanachSum I Zero))
      (banachModel.{0,0} (BanachSum J Zero)) := by
  letI := noMaxOfModelsNat hI
  letI := noMaxOfModelsNat hJ
  exact EmbeddingNormalForm.converse (positiveData hI hJ d)

theorem banachEmbedding_val (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J))
    (r : ℚ≥0) (x : RationalNormBall (BanachSum I Zero) r) :
    (banachEmbedding hI hJ d r x).val.val =
      WithLp.toLp 2 (coordinateMap (cor_index_embeddings hI hJ d) x.val.val.fst,x.val.val.snd) := by
  letI := noMaxOfModelsNat hI
  letI := noMaxOfModelsNat hJ
  rw [banachEmbedding, EmbeddingNormalForm.converse_val]
  have hv := (positiveData hI hJ d).linearMap_val x.val.val.fst x.val.val.snd
  change ((positiveData hI hJ d).linearMap x.val).val = _ at hv
  exact hv.trans (by change WithLp.toLp 2 ((1 : ℝ) • _,_) = _; rw [one_smul]; rfl)

/-- Recover block data from the intrinsically interpreted order map of a Banach embedding. -/
def banachBlockMap
    (Φ : ElementaryEmbedding (banachModel.{0,0} (BanachSum I Zero))
      (banachModel.{0,0} (BanachSum J Zero))) : BlockMap (NoninitialBlocks I) (NoninitialBlocks J) := by
  letI := noMaxOfModelsNat hI
  letI := noMaxOfModelsNat hJ
  letI := succOrderOfModelsNat hI
  letI := succOrderOfModelsNat hJ
  exact (cor_index_embeddings hI hJ).symm (EmbeddingNormalForm.orderMap hI hJ Φ)

/-- The order component recovered by Theorem 3.13 returns the prescribed block data. -/
theorem banachBlockMap_banachEmbedding (d : BlockMap (NoninitialBlocks I) (NoninitialBlocks J)) :
    banachBlockMap hI hJ (banachEmbedding hI hJ d) = d := by
  letI := noMaxOfModelsNat hI
  letI := noMaxOfModelsNat hJ
  letI := succOrderOfModelsNat hI
  letI := succOrderOfModelsNat hJ
  let Φ := banachEmbedding hI hJ d
  obtain ⟨p,_,hp⟩ := EmbeddingNormalForm.theorem3_13 hI hJ Φ
  have h₁ := hp (EmbeddingNormalForm.forward hI hJ Φ) (EmbeddingNormalForm.forward_val hI hJ Φ)
  have h₂ := hp (positiveData hI hJ d) (EmbeddingNormalForm.converse_val (positiveData hI hJ d))
  have h := congrArg EmbeddingNormalForm.Data.order (h₁.trans h₂.symm)
  change EmbeddingNormalForm.orderMap hI hJ Φ = cor_index_embeddings hI hJ d at h
  change (cor_index_embeddings hI hJ).symm (EmbeddingNormalForm.orderMap hI hJ Φ) = d
  rw [h, Equiv.symm_apply_apply]

end Banach
end
end YTheoryNIP.IndexEmbeddingBlocks
