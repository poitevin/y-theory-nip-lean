import YTheoryNIP.RelativeGapCode
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Lemmas

/-! The three-data partition of finite parameter sets from the manuscript. -/

namespace YTheoryNIP.RelativePositions

open RelativeGapCode

noncomputable section

private abbrev Points (S : Finset ℕ) := ↥(↑S : Set ℕ)

private def baseBelow (B : Finset ℕ) (x : ℕ) : Finset ℕ := B.filter (· < x)

private theorem baseBelow_mono (B : Finset ℕ) : Monotone (baseBelow B) :=
  fun _ _ h _ hw => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans_le h⟩

private theorem baseBelow_card_eq_iff (B : Finset ℕ) (x y : ℕ) :
    (baseBelow B x).card = (baseBelow B y).card ↔ baseBelow B x = baseBelow B y := by
  refine ⟨fun h => ?_,congrArg Finset.card⟩
  rcases le_total x y with hxy | hyx
  · exact Finset.eq_of_subset_of_card_le (baseBelow_mono B hxy) h.ge
  · exact (Finset.eq_of_subset_of_card_le (baseBelow_mono B hyx) h.le).symm

/-- The points of `T` in the complementary interval with `r` base
points strictly below it. This includes the initial interval at zero
and the final ray at `B.card`. -/
def intervalPoints (B T : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (T \ B).filter (fun x => (baseBelow B x).card = r)

private theorem mem_intervalPoints {B T : Finset ℕ} {r x : ℕ} :
    x ∈ intervalPoints B T r ↔ x ∈ T ∧ x ∉ B ∧ (baseBelow B x).card = r := by
  simp [intervalPoints,and_assoc]

private def bucketIso {B T T' : Finset ℕ} {r : ℕ}
    (h : (intervalPoints B T r).card = (intervalPoints B T' r).card) :
    Points (intervalPoints B T r) ≃o Points (intervalPoints B T' r) :=
  ((intervalPoints B T r).orderIsoOfFin h).symm.trans ((intervalPoints B T' r).orderIsoOfFin rfl)

/-- Equality of precisely the three pieces of data in the paper.
The third component compares the truncated gap tuple along the unique
increasing bijection of the unions, which also accounts for its length. -/
def SameData (B : Finset ℕ) (L : ℕ) (T T' : Finset ℕ) : Prop :=
  T ∩ B = T' ∩ B ∧
  (∀ r, (intervalPoints B T r).card = (intervalPoints B T' r).card) ∧
  ∃ f : Points (B ∪ T) ≃o Points (B ∪ T'), TruncatedGaps.Match L f

private theorem match_refl (L : ℕ) (S : Finset ℕ) :
    TruncatedGaps.Match L (OrderIso.refl (Points S)) :=
  ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩

private theorem match_symm {L : ℕ} {S T : Finset ℕ} {f : Points S ≃o Points T}
    (h : TruncatedGaps.Match L f) : TruncatedGaps.Match L f.symm := by
  constructor
  · intro x hx
    have hm := h.initial (f.symm x) (fun b => f.le_iff_le.mp (by simpa using hx (f b)))
    simpa using hm.symm
  · intro x y hxy hsep
    have hlt : f.symm x < f.symm y := f.symm.strictMono hxy
    have h' := h.successive _ _ hlt (fun z hxz hzy => hsep (f z)
      (by simpa using f.strictMono hxz) (by simpa using f.strictMono hzy))
    simpa using h'.symm

private theorem match_trans {L : ℕ} {S T V : Finset ℕ}
    {f : Points S ≃o Points T} {g : Points T ≃o Points V}
    (h : TruncatedGaps.Match L f) (h' : TruncatedGaps.Match L g) :
    TruncatedGaps.Match L (f.trans g) := by
  constructor
  · intro x hx
    exact (h.initial x hx).trans (h'.initial (f x) fun y => by
      simpa using f.monotone (hx (f.symm y)))
  · intro x y hxy hsep
    refine (h.successive x y hxy hsep).trans (h'.successive _ _ (f.strictMono hxy) ?_)
    intro z hxz hzy
    exact hsep (f.symm z) (by simpa using f.symm.strictMono hxz)
      (by simpa using f.symm.strictMono hzy)

private def positionSetoid (B : Finset ℕ) (L k : ℕ) : Setoid {T : Finset ℕ // T.card ≤ k} where
  r a b := SameData B L a.val b.val
  iseqv := {
    refl _ := ⟨rfl,fun _ => rfl,OrderIso.refl _,match_refl _ _⟩
    symm := fun ⟨hi,hc,f,hf⟩ => ⟨hi.symm,fun r => (hc r).symm,f.symm,match_symm hf⟩
    trans := fun ⟨hi,hc,f,hf⟩ ⟨hi',hc',g,hg⟩ =>
      ⟨hi.trans hi',fun r => (hc r).trans (hc' r),f.trans g,match_trans hf hg⟩ }

/-- The actual equivalence classes of bounded finite sets in the manuscript. -/
abbrev Classes (B : Finset ℕ) (L k : ℕ) := Quotient (positionSetoid B L k)

private def BucketPair {B T T' : Finset ℕ}
    (hc : ∀ r, (intervalPoints B T r).card = (intervalPoints B T' r).card)
    (x y : ℕ) : Prop :=
  (x = y ∧ x ∈ B) ∨ ∃ (r : ℕ) (u : Points (intervalPoints B T r)),
    x = u.val ∧ y = (bucketIso (hc r) u).val

private theorem bucketPair_lt {B T T' : Finset ℕ}
    {hc : ∀ r, (intervalPoints B T r).card = (intervalPoints B T' r).card}
    {x x' y y' : ℕ} (hx : BucketPair hc x x') (hy : BucketPair hc y y') :
    x < y ↔ x' < y' := by
  have rank_lt {r s x y : ℕ} (hx : (baseBelow B x).card = r) (hy : (baseBelow B y).card = s)
      (hrs : r < s) : x < y := by
    by_contra! h
    exact hrs.not_ge (hx ▸ hy ▸ Finset.card_le_card (baseBelow_mono B h))
  rcases hx with ⟨rfl,hx⟩ | ⟨r,u,rfl,rfl⟩ <;> rcases hy with ⟨rfl,hy⟩ | ⟨s,v,rfl,rfl⟩
  · rfl
  · have h₁ := (mem_intervalPoints.mp v.property).2.2
    have h₂ := (mem_intervalPoints.mp (bucketIso (hc s) v).property).2.2
    have he := (baseBelow_card_eq_iff B _ _).mp (h₁.trans h₂.symm)
    simpa [baseBelow,hx] using Set.ext_iff.mp (congrArg (fun S : Finset ℕ => (S : Set ℕ)) he) x
  · have h₁ := mem_intervalPoints.mp u.property
    have h₂ := mem_intervalPoints.mp (bucketIso (hc r) u).property
    have he := (baseBelow_card_eq_iff B _ _).mp (h₁.2.2.trans h₂.2.2.symm)
    have hc' : y < u.val ↔ y < (bucketIso (hc r) u).val := by
      simpa [baseBelow,hy] using Set.ext_iff.mp (congrArg (fun S : Finset ℕ => (S : Set ℕ)) he) y
    have hn₁ : u.val ≠ y := fun e => h₁.2.1 (e.symm ▸ hy)
    have hn₂ : (bucketIso (hc r) u).val ≠ y := fun e => h₂.2.1 (e.symm ▸ hy)
    omega
  · rcases lt_trichotomy r s with h | rfl | h
    · exact iff_of_true
        (rank_lt (mem_intervalPoints.mp u.property).2.2 (mem_intervalPoints.mp v.property).2.2 h)
        (rank_lt (mem_intervalPoints.mp (bucketIso (hc r) u).property).2.2
          (mem_intervalPoints.mp (bucketIso (hc s) v).property).2.2 h)
    · exact (bucketIso (hc r)).lt_iff_lt.symm
    · exact iff_of_false
        (rank_lt (mem_intervalPoints.mp v.property).2.2 (mem_intervalPoints.mp u.property).2.2 h).not_gt
        (rank_lt (mem_intervalPoints.mp (bucketIso (hc s) v).property).2.2
          (mem_intervalPoints.mp (bucketIso (hc r) u).property).2.2 h).not_gt

private theorem bucketPair_eq {B T T' : Finset ℕ}
    {hc : ∀ r, (intervalPoints B T r).card = (intervalPoints B T' r).card}
    {x x' y y' : ℕ} (hx : BucketPair hc x x') (hy : BucketPair hc y y') :
    x = y ↔ x' = y' := by
  have h₁ := bucketPair_lt hx hy
  have h₂ := bucketPair_lt hy hx
  omega

private theorem exists_base_iso {B T T' : Finset ℕ} (hi : T ∩ B = T' ∩ B)
    (hc : ∀ r, (intervalPoints B T r).card = (intervalPoints B T' r).card) :
    ∃ f : Points (B ∪ T) ≃o Points (B ∪ T'),
      (∀ x, x.val ∈ B → (f x).val = x.val) ∧
      (∀ x, x.val ∈ T ↔ (f x).val ∈ T') := by
  classical
  have hleft (x : Points (B ∪ T)) : ∃ y : Points (B ∪ T'), BucketPair hc x.val y.val := by
    by_cases hx : x.val ∈ B
    · exact ⟨⟨x.val,Finset.mem_union_left _ hx⟩,Or.inl ⟨rfl,hx⟩⟩
    · have ht := (Finset.mem_union.mp x.property).resolve_left hx
      let r := (baseBelow B x.val).card
      let u : Points (intervalPoints B T r) := ⟨x.val, mem_intervalPoints.mpr ⟨ht,hx,rfl⟩⟩
      let v := bucketIso (hc r) u
      exact ⟨⟨v.val,Finset.mem_union_right _ (mem_intervalPoints.mp v.property).1⟩,
        Or.inr ⟨r,u,rfl,rfl⟩⟩
  have hright (y : Points (B ∪ T')) : ∃ x : Points (B ∪ T), BucketPair hc x.val y.val := by
    by_cases hy : y.val ∈ B
    · exact ⟨⟨y.val,Finset.mem_union_left _ hy⟩,Or.inl ⟨rfl,hy⟩⟩
    · have ht := (Finset.mem_union.mp y.property).resolve_left hy
      let r := (baseBelow B y.val).card
      let v : Points (intervalPoints B T' r) := ⟨y.val,mem_intervalPoints.mpr ⟨ht,hy,rfl⟩⟩
      let u := (bucketIso (hc r)).symm v
      refine ⟨⟨u.val,Finset.mem_union_right _ (mem_intervalPoints.mp u.property).1⟩,Or.inr ⟨r,u,rfl,?_⟩⟩
      exact (congrArg Subtype.val ((bucketIso (hc r)).apply_symm_apply v)).symm
  choose f hf using hleft
  have hm : StrictMono f := fun x y hxy => (bucketPair_lt (hf x) (hf y)).mp hxy
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hright y
    exact ⟨x,Subtype.ext ((bucketPair_eq (hf x) hx).mp rfl)⟩
  let e := hm.orderIsoOfSurjective f hs
  refine ⟨e,fun x hx => (bucketPair_eq (hf x) (Or.inl ⟨rfl,hx⟩)).mp rfl,fun x => ?_⟩
  change x.val ∈ T ↔ (f x).val ∈ T'
  rcases hf x with ⟨he,hx⟩ | ⟨r,u,hu,hv⟩
  · have ht : x.val ∈ T ∩ B ↔ x.val ∈ T' ∩ B := by rw [hi]
    simpa [Finset.mem_inter,hx,← he] using ht
  · rw [hu,hv]
    exact iff_of_true (mem_intervalPoints.mp u.property).1
      (mem_intervalPoints.mp (bucketIso (hc r) u).property).1

private def includePoints {A B : Finset ℕ} (h : A ⊆ B) (x : Points A) : Points B :=
  ⟨x.val,h x.property⟩

private theorem fixed_iff {A C B : Finset ℕ} (f : Points A ≃o Points C)
    (hB : B ⊆ A) (hfix : ∀ x, x.val ∈ B → (f x).val = x.val)
    {S : Finset ℕ} (hS : S ⊆ B) (x : Points A) : x.val ∈ S ↔ (f x).val ∈ S := by
  constructor
  · intro hx
    rwa [hfix x (hS hx)]
  · intro hx
    let y : Points A := ⟨(f x).val,hB (hS hx)⟩
    have hy : (f y).val = (f x).val := hfix y (hS hx)
    have he : y = x := f.injective (Subtype.ext hy)
    exact he ▸ (show y.val ∈ S from hx)

private theorem restrict_iso {A C S T : Finset ℕ} (f : Points A ≃o Points C)
    (hS : S ⊆ A) (hT : T ⊆ C) (h : ∀ x, x.val ∈ S ↔ (f x).val ∈ T) :
    ∃ g : Points S ≃o Points T, ∀ x, (g x).val = (f (includePoints hS x)).val := by
  let g (x : Points S) : Points T :=
    ⟨(f (includePoints hS x)).val,(h _).mp x.property⟩
  have hm : StrictMono g := fun _ _ h => f.strictMono h
  have hs : Function.Surjective g := by
    intro y
    let x := f.symm (includePoints hT y)
    have he : f x = includePoints hT y := f.apply_symm_apply _
    have hx : x.val ∈ S := (h x).mpr (he.symm ▸ (show (includePoints hT y).val ∈ T from y.property))
    refine ⟨⟨x.val,hx⟩,Subtype.ext ?_⟩
    change (f x).val = y.val
    exact congrArg (fun p : Points C => p.val) he
  exact ⟨hm.orderIsoOfSurjective g hs,fun _ => rfl⟩

/-- Equal three-data classes give an increasing bijection fixing the base
and carrying the parameter set onto its partner. For every subset of the
base the restriction is itself a truncated-gap match. -/
theorem SameData.matching {B T T' : Finset ℕ} {L : ℕ} (h : SameData B L T T') :
    ∃ f : ↥(↑(B ∪ T) : Set ℕ) ≃o ↥(↑(B ∪ T') : Set ℕ),
      TruncatedGaps.Match L f ∧
      (∀ x, x.val ∈ B → (f x).val = x.val) ∧
      (∀ x, x.val ∈ T ↔ (f x).val ∈ T') ∧
      ∀ (S : Finset ℕ) (hS : S ⊆ B),
        ∃ g : ↥(↑(S ∪ T) : Set ℕ) ≃o ↥(↑(S ∪ T') : Set ℕ),
          TruncatedGaps.Match L g ∧
          ∀ x, (g x).val = (f ⟨x.val,Finset.union_subset_union_left hS x.property⟩).val := by
  obtain ⟨hi,hc,e,he⟩ := h
  obtain ⟨f,hfix,hpar⟩ := exists_base_iso hi hc
  have heq : e = f := Subsingleton.elim _ _
  rw [heq] at he
  refine ⟨f,he,hfix,hpar,fun S hS => ?_⟩
  have hmem (x : Points (B ∪ T)) : x.val ∈ S ∪ T ↔ (f x).val ∈ S ∪ T' := by
    simp only [Finset.mem_union]
    exact or_congr (fixed_iff f Finset.subset_union_left hfix hS x) (hpar x)
  have hleft : S ∪ T ⊆ B ∪ T := Finset.union_subset_union_left hS
  have hright : S ∪ T' ⊆ B ∪ T' := Finset.union_subset_union_left hS
  obtain ⟨g,hg⟩ := restrict_iso f hleft hright hmem
  have hvalue (x : Points (S ∪ T)) : (g x).val = (f ⟨x.val,hleft x.property⟩).val := hg x
  exact ⟨g,he.restrict g hleft hvalue,hvalue⟩

private theorem sameData_of_match {B T T' : Finset ℕ} {L : ℕ}
    (f : Points (B ∪ T) ≃o Points (B ∪ T')) (hgap : TruncatedGaps.Match L f)
    (hfix : ∀ x, x.val ∈ B → (f x).val = x.val)
    (hpar : ∀ x, x.val ∈ T ↔ (f x).val ∈ T') : SameData B L T T' := by
  have hbelow (x : Points (B ∪ T)) : baseBelow B x.val = baseBelow B (f x).val := by
    ext b
    simp only [baseBelow,Finset.mem_filter]
    constructor <;> rintro ⟨hb,hl⟩ <;> refine ⟨hb,?_⟩
    · let z : Points (B ∪ T) := ⟨b,Finset.mem_union_left _ hb⟩
      have hl' : (f z).val < (f x).val := f.strictMono hl
      rwa [hfix z hb] at hl'
    · let z : Points (B ∪ T) := ⟨b,Finset.mem_union_left _ hb⟩
      exact f.lt_iff_lt.mp (show (f z).val < (f x).val from hfix z hb ▸ hl)
  refine ⟨?_,fun r => ?_,f,hgap⟩
  · ext x
    simp only [Finset.mem_inter]
    by_cases hx : x ∈ B
    · let z : Points (B ∪ T) := ⟨x,Finset.mem_union_left _ hx⟩
      simpa [hx,hfix z hx] using hpar z
    · simp [hx]
  · have hS : intervalPoints B T r ⊆ B ∪ T :=
      fun _ hx => Finset.mem_union_right _ (mem_intervalPoints.mp hx).1
    have hT : intervalPoints B T' r ⊆ B ∪ T' :=
      fun _ hx => Finset.mem_union_right _ (mem_intervalPoints.mp hx).1
    have hmem (x : Points (B ∪ T)) :
        x.val ∈ intervalPoints B T r ↔ (f x).val ∈ intervalPoints B T' r := by
      simp only [mem_intervalPoints,hbelow x]
      exact and_congr (hpar x) (and_congr
        (not_congr (fixed_iff f Finset.subset_union_left hfix (fun _ h => h) x)) Iff.rfl)
    obtain ⟨g,_⟩ := restrict_iso f hS hT hmem
    have hcard := Fintype.card_congr g.toEquiv
    change Fintype.card ↥(intervalPoints B T r) = Fintype.card ↥(intervalPoints B T' r) at hcard
    simpa only [Fintype.card_coe] using hcard

private def listing (T : Finset ℕ) {n : ℕ} (h : T.card = n) : Fin n → ℕ :=
  fun i => (T.orderIsoOfFin h i).val

private theorem support_listing (T : Finset ℕ) {n : ℕ} (h : T.card = n) :
    support (listing T h) = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (T.orderIsoOfFin h i).property
  · intro hx
    obtain ⟨i,hi⟩ := (T.orderIsoOfFin h).surjective ⟨x,hx⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

private theorem sameData_of_equal_code {B T T' : Finset ℕ} {L n : ℕ}
    (ht : T.card = n) (ht' : T'.card = n)
    (h : code B L (listing T ht) = code B L (listing T' ht')) :
    SameData B L T T' := by
  have hex := exists_match h
  rw [support_listing, support_listing] at hex
  obtain ⟨f,hgap,hfix,hm⟩ := hex
  apply sameData_of_match f hgap hfix
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (T.orderIsoOfFin ht).surjective ⟨x.val,hx⟩
    have he := hm x i (congrArg Subtype.val hi).symm
    rw [he]
    exact (T'.orderIsoOfFin ht' i).property
  · intro hx
    obtain ⟨i,hi⟩ := (T'.orderIsoOfFin ht').surjective ⟨(f x).val,hx⟩
    let z : Points (B ∪ T) := ⟨listing T ht i,
      Finset.mem_union_right _ (T.orderIsoOfFin ht i).property⟩
    have he : f z = f x := Subtype.ext ((hm z i rfl).trans (congrArg Subtype.val hi))
    have hz := f.injective he
    exact hz ▸ (show z.val ∈ T from (T.orderIsoOfFin ht i).property)

/-- Send a bounded parameter set to its class in the three-data partition. -/
def classOf (B : Finset ℕ) (L k : ℕ) (T : Finset ℕ) (hT : T.card ≤ k) : Classes B L k :=
  Quotient.mk _ ⟨T,hT⟩

theorem class_eq_iff {B T T' : Finset ℕ} {L k : ℕ} (hT : T.card ≤ k) (hT' : T'.card ≤ k) :
    classOf B L k T hT = classOf B L k T' hT' ↔ SameData B L T T' :=
  Quotient.eq

private abbrev SizedCode (B : Finset ℕ) (L k : ℕ) :=
  Σ t : Fin (k+1), Code B L t.val

private def sizedCode (B : Finset ℕ) (L k : ℕ) (T : {T : Finset ℕ // T.card ≤ k}) :
    SizedCode B L k :=
  ⟨⟨T.val.card,Nat.lt_succ_of_le T.property⟩,code B L (listing T.val rfl)⟩

private theorem sameData_of_sizedCode_eq {B : Finset ℕ} {L k : ℕ}
    {T T' : {T : Finset ℕ // T.card ≤ k}} (h : sizedCode B L k T = sizedCode B L k T') :
    SameData B L T.val T'.val := by
  have lift {n m : Fin (k+1)} (h₁ : T.val.card = n.val) (h₂ : T'.val.card = m.val)
      (he : (⟨n,code B L (listing T.val h₁)⟩ : SizedCode B L k) =
        ⟨m,code B L (listing T'.val h₂)⟩) : SameData B L T.val T'.val := by
    have he' : n = m := congrArg Sigma.fst he
    subst m
    exact sameData_of_equal_code h₁ h₂ ((Sigma.mk.inj_iff.mp he).2.eq)
  exact lift rfl rfl h

private def classConstant (L k : ℕ) : ℕ :=
  ∑ t : Fin (k+1), NormFormula.HalfGraph.orderTypeConstant t.val *
    (L+1)^(t.val*t.val) * (4*L+7)^t.val

private theorem card_sizedCode (B : Finset ℕ) (L k : ℕ) :
    Fintype.card (SizedCode B L k) ≤ classConstant L k * (B.card+1)^k := by
  rw [Fintype.card_sigma, classConstant, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  exact (card_code_le B L t.val).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ t.isLt)))

/-- The actual partition in the manuscript has at most
`C * (B.card+1)^k` classes, with `C` independent of the base set.
The finer code is used to count these classes by choosing one
representative of each class and coding its sorted parameter set. -/
theorem partition_polynomial (L k : ℕ) :
    ∃ C : ℕ, ∀ B : Finset ℕ,
      Finite (Classes B L k) ∧ Nat.card (Classes B L k) ≤ C * (B.card+1)^k := by
  classical
  refine ⟨classConstant L k,fun B => ?_⟩
  let f (c : Classes B L k) := sizedCode B L k (Quotient.out c)
  have hf : Function.Injective f := by
    intro a b hab
    have h := sameData_of_sizedCode_eq hab
    have he : Quotient.mk (positionSetoid B L k) (Quotient.out a) =
        Quotient.mk (positionSetoid B L k) (Quotient.out b) := Quotient.sound h
    simpa only [Quotient.out_eq] using he
  refine ⟨Finite.of_injective f hf,?_⟩
  exact (Nat.card_le_card_of_injective f hf).trans (by
    rw [Nat.card_eq_fintype_card]; exact card_sizedCode B L k)

end
end YTheoryNIP.RelativePositions
