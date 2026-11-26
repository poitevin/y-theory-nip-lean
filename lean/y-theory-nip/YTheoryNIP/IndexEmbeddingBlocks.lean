import YTheoryNIP.OrderBlockAutomorphisms

/-! Elementary index embeddings in the split convex-block orders. -/

namespace YTheoryNIP.IndexEmbeddingBlocks

open IndexBlocks SpectrumOrders OrderBlockAutomorphisms
open ElementaryCoordinateEmbedding OrderPresentation
open FirstOrder Order Function Relation
open scoped FirstOrder

noncomputable section

private theorem map_iterate {I J : Type*} [LinearOrder I] [NoMaxOrder I] [SuccOrder I]
    [LinearOrder J] [NoMaxOrder J] [SuccOrder J]
    (f : ElementaryOrderMap I J) (n : ℕ) (x : I) :
    f (succ^[n] x) = succ^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ElementaryCellMap.map_succ, ih,
      Function.iterate_succ_apply']

/-- When (x) precedes (y), their interval is finite exactly when
a finite successor offset from (x) reaches or exceeds (y). -/
theorem related_iff_bounded {I : Type*} [LinearOrder I] [NoMaxOrder I] [SuccOrder I]
    {x y : I} (hxy : x ≤ y) : Related x y ↔ ∃ n : ℕ, y ≤ succ^[n] x := by
  constructor
  · intro h
    have hp := related_iff_steps.mp h
    clear h hxy
    induction hp with
    | refl => exact ⟨0,le_rfl⟩
    | @tail y z _ hstep ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      rw [Function.iterate_succ_apply']
      have hz : z ≤ succ y := hstep.elim (fun h => h.succ_eq.ge)
        (fun h => h.le.trans (le_succ _))
      exact hz.trans (Order.succ_le_succ hn)
  · rintro ⟨n,hn⟩
    have path (k : ℕ) : ReflTransGen (fun x y : I => x ⋖ y ∨ y ⋖ x) x (succ^[k] x) := by
      induction k with
      | zero => exact .refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail (Or.inl (covBy_succ _))
    have hr := related_iff_steps.mpr (path n)
    unfold Related at *
    rw [Set.uIcc_of_le hxy]
    rw [Set.uIcc_of_le (hxy.trans hn)] at hr
    exact hr.subset (Set.Icc_subset_Icc_right hn)

/-- An elementary embedding preserves and reflects the finite-interval relation. -/
theorem related_map_iff {I J : Type*} [LinearOrder I] [NoMaxOrder I] [SuccOrder I]
    [LinearOrder J] [NoMaxOrder J] [SuccOrder J]
    (f : ElementaryOrderMap I J) (x y : I) : Related (f x) (f y) ↔ Related x y := by
  have hle {a b : I} : f a ≤ f b ↔ a ≤ b :=
    not_lt.symm.trans ((not_congr (lt_iff f (i := b) (j := a))).trans not_lt)
  have h (a b : I) (hab : a ≤ b) : Related (f a) (f b) ↔ Related a b := by
    rw [related_iff_bounded (hle.mpr hab), related_iff_bounded hab]
    apply exists_congr
    intro n
    rw [← map_iterate f n a]
    exact hle
  rcases le_total x y with hxy | hyx
  · exact h x y hxy
  · exact ⟨fun h' => related_equivalence.symm ((h y x hyx).mp (related_equivalence.symm h')),
      fun h' => related_equivalence.symm ((h y x hyx).mpr (related_equivalence.symm h'))⟩

variable {B C : Type*} [LinearOrder B] [LinearOrder C]

/-- An order embedding of noninitial blocks and a source-indexed integer shift. -/
structure BlockMap (B C : Type*) [LinearOrder B] [LinearOrder C] where
  blocks : B ↪o C
  shift : B → ℤ

/-- The prescribed blockwise map on the split orders. -/
def shiftedMap (d : BlockMap B C) (x : SumOrder B) : SumOrder C :=
  match ofLex x with
  | .inl n => initial C n
  | .inr p => atBlock C (d.blocks (ofLex p).1) ((ofLex p).2 + d.shift (ofLex p).1)

theorem shiftedMap_initial (d : BlockMap B C) (n : ℕ) :
    shiftedMap d (initial B n) = initial C n := rfl

theorem shiftedMap_atBlock (d : BlockMap B C) (b : B) (z : ℤ) :
    shiftedMap d (atBlock B b z) = atBlock C (d.blocks b) (z + d.shift b) := rfl

private theorem shiftedMap_strictMono (d : BlockMap B C) : StrictMono (shiftedMap d) := by
  intro x y h
  obtain ⟨x,rfl⟩ := toLex.surjective x
  obtain ⟨y,rfl⟩ := toLex.surjective y
  cases x with
  | inl n =>
    cases y with
    | inl m =>
      change initial C n < initial C m
      exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp h)
    | inr p => exact Sum.Lex.inl_lt_inr _ _
  | inr p =>
    cases y with
    | inl n => exact (Sum.Lex.not_inr_lt_inl h).elim
    | inr q =>
      obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective p
      obtain ⟨⟨c,w⟩,rfl⟩ := toLex.surjective q
      apply Sum.Lex.inr_lt_inr_iff.mpr
      apply Prod.Lex.toLex_lt_toLex.mpr
      rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp h) with hlt | ⟨rfl,hzw⟩
      · exact Or.inl (d.blocks.strictMono hlt)
      · refine Or.inr ⟨rfl, ?_⟩
        change z + d.shift b < w + d.shift b
        change z < w at hzw
        omega

private theorem shiftedMap_succ (d : BlockMap B C) (x : SumOrder B) :
    shiftedMap d (succ x) = succ (shiftedMap d x) := by
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl n => rfl
  | inr p =>
    obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective p
    change atBlock C (d.blocks b) ((z+1) + d.shift b) =
      atBlock C (d.blocks b) ((z + d.shift b)+1)
    rw [add_right_comm]

/-- All prescribed blockwise maps are elementary by the finite order-type criterion. -/
def splitEmbedding (d : BlockMap B C) : ElementaryOrderMap (SumOrder B) (SumOrder C) :=
  DiscreteOrderTheory.elementaryOfPreservesBotSucc
    (OrderEmbedding.ofStrictMono (shiftedMap d) (shiftedMap_strictMono d)) rfl (shiftedMap_succ d)
    (fun _ h => (OrderPresentation.exists_predecessor (sum_modelsNat B) h).imp fun _ h => h.succ_eq)
    (fun _ h => (OrderPresentation.exists_predecessor (sum_modelsNat C) h).imp fun _ h => h.succ_eq)

theorem splitEmbedding_apply (d : BlockMap B C) (x : SumOrder B) :
    splitEmbedding d x = shiftedMap d x := rfl

variable (f : ElementaryOrderMap (SumOrder B) (SumOrder C))

/-- Elementary embeddings send the successive points of the initial block to the same positions. -/
theorem maps_initial (n : ℕ) : f (initial B n) = initial C n := by
  induction n with
  | zero => exact map_bot f
  | succ n ih =>
    change f (succ (initial B n)) = succ (initial C n)
    rw [ElementaryCellMap.map_succ, ih]

private theorem image_noninitial (b : B) (z : ℤ) :
    ∃ c w, f (atBlock B b z) = atBlock C c w := by
  obtain ⟨x,hx⟩ := toLex.surjective (f (atBlock B b z))
  cases x with
  | inl n =>
    have he := (indexEmbedding f).injective ((maps_initial f n).trans hx)
    exact (Sum.inl_ne_inr (congrArg ofLex he)).elim
  | inr p =>
    obtain ⟨⟨c,w⟩,rfl⟩ := toLex.surjective p
    exact ⟨c,w,hx.symm⟩

private def label (b : B) : C := Classical.choose (image_noninitial f b 0)

private def offset (b : B) : ℤ := Classical.choose (Classical.choose_spec (image_noninitial f b 0))

private theorem image_zero (b : B) :
    f (atBlock B b 0) = atBlock C (label f b) (offset f b) :=
  Classical.choose_spec (Classical.choose_spec (image_noninitial f b 0))

private theorem label_strictMono : StrictMono (label f) := by
  intro b c hbc
  have hs : atBlock B b 0 < atBlock B c 0 :=
    Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hbc))
  have hlt := (lt_iff f).mpr hs
  rw [image_zero, image_zero] at hlt
  rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp hlt) with h | ⟨he,_⟩
  · exact h
  · change label f b = label f c at he
    have hsame : blockOf (f (atBlock B b 0)) = blockOf (f (atBlock B c 0)) := by
      rw [image_zero, image_zero, blockOf_right, blockOf_right, he]
    have hrel := (related_map_iff f _ _).mp (blockOf_eq_iff.mp hsame)
    have hh := blockOf_eq_iff.mpr hrel
    rw [blockOf_right, blockOf_right] at hh
    exact (hbc.ne ((blockOrderOfSum B).injective (Subtype.ext hh))).elim

private theorem image_at_label (b : B) (z : ℤ) :
    ∃ w, f (atBlock B b z) = atBlock C (label f b) w := by
  obtain ⟨c,w,hcw⟩ := image_noninitial f b z
  have hb : blockOf (atBlock B b z) = blockOf (atBlock B b 0) := by
    rw [blockOf_right, blockOf_right]
  have hr := blockOf_eq_iff.mpr ((related_map_iff f _ _).mpr (blockOf_eq_iff.mp hb))
  rw [hcw, image_zero, blockOf_right, blockOf_right] at hr
  have he : c = label f b := (blockOrderOfSum C).injective (Subtype.ext hr)
  exact ⟨w,he ▸ hcw⟩

private def fiber (b : B) (z : ℤ) : ℤ := Classical.choose (image_at_label f b z)

private theorem image_fiber (b : B) (z : ℤ) :
    f (atBlock B b z) = atBlock C (label f b) (fiber f b z) :=
  Classical.choose_spec (image_at_label f b z)

private theorem fiber_succ (b : B) (z : ℤ) :
    fiber f b (z+1) = fiber f b z + 1 := by
  have h := ElementaryCellMap.map_succ f (atBlock B b z)
  change f (atBlock B b (z+1)) = succ (f (atBlock B b z)) at h
  rw [image_fiber f b (z+1), image_fiber f b z] at h
  exact ((atBlock_eq_iff C).mp h).2

private theorem fiber_translation (b : B) (z : ℤ) : fiber f b z = z + offset f b := by
  induction z using Int.induction_on with
  | zero =>
    rw [zero_add]
    exact ((atBlock_eq_iff C).mp ((image_fiber f b 0).symm.trans (image_zero f b))).2
  | succ z ih =>
    rw [fiber_succ, ih]
    omega
  | pred z ih =>
    have h := fiber_succ f b (-(z : ℤ)-1)
    rw [sub_add_cancel, ih] at h
    omega

/-- Extract the increasing block map and source-indexed translations. -/
def extract : BlockMap B C :=
  ⟨OrderEmbedding.ofStrictMono (label f) (label_strictMono f), offset f⟩

theorem extract_atBlock (b : B) (z : ℤ) :
    f (atBlock B b z) = atBlock C ((extract f).blocks b) (z + (extract f).shift b) := by
  exact (image_fiber f b z).trans (congrArg (atBlock C (label f b)) (fiber_translation f b z))

/-- An elementary embedding covers the entire target integer block on each source block. -/
theorem range_block (b : B) :
    Set.range (fun z => f (atBlock B b z)) = Set.range (atBlock C ((extract f).blocks b)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    exact ⟨z + (extract f).shift b, (extract_atBlock f b z).symm⟩
  · rintro _ ⟨w,rfl⟩
    refine ⟨w - (extract f).shift b, ?_⟩
    change f (atBlock B b (w - (extract f).shift b)) = atBlock C ((extract f).blocks b) w
    rw [extract_atBlock, sub_add_cancel]

private theorem splitEmbedding_injective :
    Injective (splitEmbedding (B := B) (C := C)) := by
  intro d e h
  have h0 (b : B) : d.blocks b = e.blocks b ∧ d.shift b = e.shift b := by
    have he := congrArg (fun f : ElementaryOrderMap (SumOrder B) (SumOrder C) => f (atBlock B b 0)) h
    change shiftedMap d (atBlock B b 0) = shiftedMap e (atBlock B b 0) at he
    rw [shiftedMap_atBlock, shiftedMap_atBlock, zero_add, zero_add] at he
    exact (atBlock_eq_iff C).mp he
  have hb : d.blocks = e.blocks := DFunLike.ext _ _ fun b => (h0 b).1
  have hs : d.shift = e.shift := funext fun b => (h0 b).2
  cases d
  cases e
  simp_all only

/-- The block normal form is a bijection on elementary embeddings of the split orders. -/
def splitEquiv : BlockMap B C ≃ ElementaryOrderMap (SumOrder B) (SumOrder C) :=
  Equiv.ofBijective splitEmbedding ⟨splitEmbedding_injective, fun f => by
    letI := structureOfOrder (SumOrder B)
    letI := structureOfOrder (SumOrder C)
    refine ⟨extract f, FirstOrder.Language.ElementaryEmbedding.ext fun x => ?_⟩
    obtain ⟨x,rfl⟩ := toLex.surjective x
    cases x with
    | inl n => exact (maps_initial f n).symm
    | inr p =>
      obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective p
      exact (extract_atBlock f b z).symm⟩

end
end YTheoryNIP.IndexEmbeddingBlocks
