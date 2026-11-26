import YTheoryNIP.OmittedColumn
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Metrizable.Uniformity

/-! Weak limits of the ordered-pair seminorm. -/

namespace YTheoryNIP.WeakPairLimit

open Filter Set HilbertCoordinates
open scoped ENNReal RealInnerProductSpace Topology Pointwise

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence to zero tested against all vectors of a real Hilbert space. -/
def WeaklyNull (z : ℕ → H) : Prop :=
  ∀ v : H, Tendsto (fun n => ⟪z n, v⟫) atTop (𝓝 0)

/-- The inner-product test is convergence for the usual weak topology. -/
theorem weaklyNull_iff_weakSpace [CompleteSpace H] (z : ℕ → H) :
    WeaklyNull z ↔ Tendsto (fun n => toWeakSpace ℝ H (z n)) atTop (𝓝 0) := by
  have hinj : Function.Injective (topDualPairing ℝ H).flip := by
    intro x y h
    have hd : ⟪x - y, x - y⟫ = 0 := by
      rw [inner_sub_right, sub_eq_zero]
      exact DFunLike.congr_fun h (InnerProductSpace.toDual ℝ H (x-y))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)
  have hEval : Tendsto (fun n => toWeakSpace ℝ H (z n)) atTop (𝓝 0) ↔
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (z n)) atTop (𝓝 0) := by
    have h := WeakBilin.tendsto_iff_forall_eval_tendsto
      (B := (topDualPairing ℝ H).flip) (l := atTop)
      (f := fun n => toWeakSpace ℝ H (z n))
      (x := (0 : WeakBilin (topDualPairing ℝ H).flip)) hinj
    change Tendsto (fun n => toWeakSpace ℝ H (z n)) atTop (𝓝 0) ↔
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (z n)) atTop (𝓝 (f (0 : H))) at h
    simpa only [map_zero] using h
  rw [hEval]
  constructor
  · intro hz f
    let v := (InnerProductSpace.toDual ℝ H).symm f
    refine (hz v).congr fun n => ?_
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  · intro hz v
    refine (hz (InnerProductSpace.toDual ℝ H v)).congr fun n => ?_
    exact real_inner_comm _ _

theorem WeaklyNull.norm_bounded [CompleteSpace H] {z : ℕ → H} (hz : WeaklyNull z) :
    ∃ C : ℝ, ∀ n, ‖z n‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun n => InnerProductSpace.toDualMap ℝ H (z n)) (fun x => by
      obtain ⟨C, hC⟩ := ((hz x).norm).bddAbove_range
      exact ⟨C, fun n => hC (mem_range_self n)⟩)
  exact ⟨C, fun n => (InnerProductSpace.toDualMap ℝ H).norm_map (z n) ▸ hC n⟩

/-- The evaluation of a square-summable family tends to zero off finite sets. -/
theorem finite_large_coordinates {J : Type*} (u : L2 J) {η : ℝ} (hη : 0 < η) :
    {i | η ≤ |u i|}.Finite := by
  have hs : Summable (fun i : J => (u i) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hf : {i : J | η ^ 2 ≤ (u i) ^ 2}.Finite := by
    simpa using hs.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hη)
  exact hf.subset fun i hi => by
    change η ≤ |u i| at hi
    simpa [sq_abs] using (sq_le_sq₀ hη.le (abs_nonneg (u i))).2 hi

theorem large_coordinates_ncard_mul_sq_le {J : Type*} (u : L2 J) {η : ℝ} (hη : 0 < η) :
    (({i | η ≤ |u i|} : Set J).ncard : ℝ) * η ^ 2 ≤ ‖u‖ ^ 2 := by
  classical
  let hf := finite_large_coordinates u hη
  let s := hf.toFinset
  have hlo : (s.card : ℝ) * η ^ 2 ≤ ∑ i ∈ s, (u i) ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum s (fun i => (u i) ^ 2) (η ^ 2) (fun i hi => by
        have h : η ≤ |u i| := hf.mem_toFinset.mp hi
        simpa [sq_abs] using (sq_le_sq₀ hη.le (abs_nonneg (u i))).2 h)
  have hhi : ∑ i ∈ s, (u i) ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u s
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact hlo.trans hhi

variable {I : Type*} [LinearOrder I] [OrderBot I]

theorem WeaklyNull.row_tendsto {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z) (i : I) :
    Tendsto (fun n => (z n).fst i) atTop (𝓝 0) := by
  simpa only [inner_row] using hz (row i)

theorem WeaklyNull.col_tendsto {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (j : OmittedColumn.Columns I) :
    Tendsto (fun n => (z n).snd j) atTop (𝓝 0) := by
  simpa only [inner_col] using hz (col j)

omit [OrderBot I] in
/-- Only finitely many elements of a linear order can have at most a fixed
number of predecessors. The bound uses extended cardinality for infinite gaps. -/
theorem finite_short_initial_segments (m : ℕ) : {j : I | (Iio j).encard ≤ m}.Finite := by
  classical
  by_contra hn
  have hinf : {j : I | (Iio j).encard ≤ m}.Infinite := hn
  obtain ⟨s, hs, hf, hcard⟩ := hinf.exists_subset_ncard_eq (m + 2)
  let t := hf.toFinset
  have ht : t.card = m + 2 := by rwa [← Set.ncard_eq_toFinset_card s hf]
  have htn : t.Nonempty := Finset.card_pos.mp (by omega)
  let j := t.max' htn
  have hj : j ∈ t := Finset.max'_mem _ _
  have hjm : (Iio j).encard ≤ m := hs (hf.mem_toFinset.mp hj)
  have hsub : (↑(t.erase j) : Set I) ⊆ Iio j := by
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (Finset.le_max' t i hi'.2) hi'.1
  have hc := (Set.encard_mono hsub).trans hjm
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem hj, ht] at hc
  have hbad : m + 2 - 1 ≤ m := by exact_mod_cast hc
  omega

variable [NoMaxOrder I]

/-- The ordered-pair seminorm restricted to pairs with both endpoints outside S. -/
def qAvoid (S : Finset I) : Seminorm ℝ (OmittedColumn.Space I) :=
  CoordinateSeminorm.seminorm (fun p : {p : CellGraph.Cell I // p.row ∉ S ∧ p.col ∉ S} =>
    OmittedColumn.pairIndices I p.val)

omit [NoMaxOrder I] in
private theorem abs_pair_le_qAvoid (S : Finset I) (x : OmittedColumn.Space I)
    {i j : I} (hij : i < j) (hi : i ∉ S) (hj : j ∉ S) :
    |x.fst i + x.snd ⟨j, bot_lt_of_lt hij⟩| ≤ qAvoid S x := by
  let p : {p : CellGraph.Cell I // p.row ∉ S ∧ p.col ∉ S} := ⟨⟨i,j,hij⟩,hi,hj⟩
  let indices (t : {p : CellGraph.Cell I // p.row ∉ S ∧ p.col ∉ S}) :=
    OmittedColumn.pairIndices I t.val
  change |CoordinateSeminorm.coordinate indices p x| ≤ CoordinateSeminorm.seminorm indices x
  exact CoordinateSeminorm.abs_coordinate_le indices p x

theorem qAvoid_le (S : Finset I) (x : OmittedColumn.Space I) :
    qAvoid S x ≤ OmittedColumn.q I x := by
  obtain ⟨i, _, hi⟩ := ((Set.Ioi_infinite (⊥ : I)).diff S.finite_toSet).nonempty
  obtain ⟨j, hij, hj⟩ := ((Set.Ioi_infinite i).diff S.finite_toSet).nonempty
  letI : Nonempty {p : CellGraph.Cell I // p.row ∉ S ∧ p.col ∉ S} := ⟨⟨⟨i,j,hij⟩,hi,hj⟩⟩
  unfold qAvoid
  rw [CoordinateSeminorm.seminorm_apply]
  apply ciSup_le
  intro p
  exact OmittedColumn.abs_coordinate_le_q I p.val x

private theorem large_encard_le {J : Type*} (u : L2 J) {C η : ℝ}
    (hu : ‖u‖ ≤ C) (hη : 0 < η) :
    ({i | η ≤ |u i|} : Set J).encard ≤ (⌊C^2 / η^2⌋₊ : ℕ∞) := by
  rw [Set.encard_le_coe_iff_finite_ncard_le]
  refine ⟨finite_large_coordinates u hη, ?_⟩
  rw [Nat.le_floor_iff (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  exact (large_coordinates_ncard_mul_sq_le u hη).trans
    ((sq_le_sq₀ (norm_nonneg u) ((norm_nonneg u).trans hu)).mpr hu)

omit [OrderBot I] [NoMaxOrder I] in
private theorem exists_row_outside (S : Finset I) (u : L2 I) {C η : ℝ}
    (hu : ‖u‖ ≤ C) (hη : 0 < η) (j : I)
    (hj : ¬ (Iio j).encard ≤ (↑(S.card + ⌊C^2 / η^2⌋₊) : ℕ∞)) :
    ∃ i < j, i ∉ S ∧ |u i| < η := by
  classical
  by_contra! h
  apply hj
  have hsub : Iio j ⊆ (↑S : Set I) ∪ {i | η ≤ |u i|} := by
    intro i hi
    by_cases hs : i ∈ S
    · exact Or.inl hs
    · exact Or.inr (h i hi hs)
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_add]
  exact add_le_add_right (large_encard_le u hu hη) _

private theorem exists_col_outside (S : Finset I) (v : L2 (OmittedColumn.Columns I))
    {η : ℝ} (hη : 0 < η) (i : I) :
    ∃ j : OmittedColumn.Columns I, i < j.val ∧ j.val ∉ S ∧ |v j| < η := by
  let bad := (↑S : Set I) ∪ Subtype.val '' {j | η ≤ |v j|}
  have hf : bad.Finite := S.finite_toSet.union ((finite_large_coordinates v hη).image _)
  obtain ⟨j, hj, hb⟩ := ((Set.Ioi_infinite i).diff hf).nonempty
  refine ⟨⟨j,bot_lt_of_lt hj⟩,hj,fun hs => hb (Or.inl hs),?_⟩
  exact lt_of_not_ge fun hv => hb (Or.inr ⟨⟨j,bot_lt_of_lt hj⟩,hv,rfl⟩)

private theorem small_abs_eventually {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, |f n| < η := by
  have h : Tendsto (fun n => |f n|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, abs_zero] using hf.norm
  exact h.eventually_lt_const hη

/-- Deleting any finite set of endpoints does not affect the asymptotic
seminorm of a weakly null sequence. -/
theorem eventually_q_le_qAvoid {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (S : Finset I) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, OmittedColumn.q I (z n) ≤ qAvoid S (z n) + 2 * η := by
  classical
  obtain ⟨C,hC⟩ := hz.norm_bounded
  let m := S.card + ⌊C^2 / η^2⌋₊
  have hrow := S.eventually_all.mpr fun i _ => small_abs_eventually (hz.row_tendsto i) hη
  have hfinite : {j : OmittedColumn.Columns I | j.val ∈ S ∨ (Iio j.val).encard ≤ m}.Finite :=
    (S.finite_toSet.union (finite_short_initial_segments m)).preimage Subtype.val_injective.injOn
  have hcol := hfinite.eventually_all.mpr fun j _ => small_abs_eventually (hz.col_tendsto j) hη
  filter_upwards [hrow,hcol] with n hnrow hncol
  obtain ⟨j,hj⟩ := exists_gt (⊥ : I)
  letI : Nonempty (CellGraph.Cell I) := ⟨⟨⊥,j,hj⟩⟩
  rw [OmittedColumn.q_apply]
  apply ciSup_le
  intro p
  let j : OmittedColumn.Columns I := ⟨p.col,bot_lt_of_lt p.row_lt_col⟩
  change |(z n).fst p.row + (z n).snd j| ≤ _
  by_cases hr : p.row ∈ S
  · have hsmall := hnrow p.row hr
    by_cases hshort : (Iio p.col).encard ≤ (m : ℕ∞)
    · have hsmall' := hncol j (Or.inr hshort)
      exact (abs_add_le _ _).trans (by linarith [apply_nonneg (qAvoid S) (z n)])
    · obtain ⟨i,hi,hiS,his⟩ := exists_row_outside S (z n).fst
        ((WithLp.norm_fst_le _ (z n)).trans (hC n)) hη p.col hshort
      by_cases hjS : p.col ∈ S
      · have hsmall' := hncol j (Or.inl hjS)
        exact (abs_add_le _ _).trans (by linarith [apply_nonneg (qAvoid S) (z n)])
      · have hb := abs_pair_le_qAvoid S (z n) hi hiS hjS
        calc
          _ = |((z n).fst i + (z n).snd j) + ((z n).fst p.row - (z n).fst i)| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (by
            have hd := abs_sub_le ((z n).fst p.row) (0 : ℝ) ((z n).fst i)
            change |(z n).fst i + (z n).snd j| ≤ _ at hb
            simp only [sub_zero, zero_sub, abs_neg] at hd
            linarith)
  · by_cases hc : p.col ∈ S
    · obtain ⟨k,hk,hkS,hks⟩ := exists_col_outside S (z n).snd hη p.row
      have hb := abs_pair_le_qAvoid S (z n) hk hr hkS
      have hjs := hncol j (Or.inl hc)
      calc
        _ = |((z n).fst p.row + (z n).snd k) + ((z n).snd j - (z n).snd k)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by
          have hd := abs_sub_le ((z n).snd j) (0 : ℝ) ((z n).snd k)
          change |(z n).fst p.row + (z n).snd k| ≤ _ at hb
          simp only [sub_zero, zero_sub, abs_neg] at hd
          linarith)
    · exact (abs_pair_le_qAvoid S (z n) p.row_lt_col hr hc).trans (by linarith)

theorem tendsto_qAvoid {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (S : Finset I) {κ : ℝ} (hq : Tendsto (fun n => OmittedColumn.q I (z n)) atTop (𝓝 κ)) :
    Tendsto (fun n => qAvoid S (z n)) atTop (𝓝 κ) := by
  apply hq.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_q_le_qAvoid hz S (show 0 < ε / 3 by positivity)] with n hn
  simp only [Real.dist_eq, sub_zero, abs_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr (qAvoid_le _ _))]
  linarith

def signed (sign : Bool) (a : ℝ) : ℝ := if sign then a else -a

private theorem abs_signed (sign : Bool) (a : ℝ) : |signed sign a| = |a| := by
  cases sign <;> simp [signed]

/-- Upper extreme for the indicated sign. The lower extreme is the negative
of the upper extreme of the negated coordinates. -/
def extreme {J : Type*} (sign : Bool) (u : L2 J) (s : Set J) : ℝ :=
  sSup ((fun i => signed sign (u i)) '' s)

private theorem abs_apply_le {J : Type*} (u : L2 J) (j : J) : |u j| ≤ ‖u‖ := by
  simpa only [← Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u j

private theorem signed_le_norm {J : Type*} (sign : Bool) (u : L2 J) (j : J) :
    signed sign (u j) ≤ ‖u‖ :=
  (le_abs_self _).trans ((abs_signed _ _).trans_le (abs_apply_le _ _))

private theorem signed_le_extreme {J : Type*} (sign : Bool) (u : L2 J) {s : Set J}
    {i : J} (hi : i ∈ s) : signed sign (u i) ≤ extreme sign u s :=
  le_csSup ⟨‖u‖, by rintro _ ⟨j,_,rfl⟩; exact signed_le_norm _ _ _⟩ ⟨i,hi,rfl⟩

private theorem extreme_le {J : Type*} (sign : Bool) (u : L2 J) {s : Set J}
    (hs : s.Nonempty) {r : ℝ} (h : ∀ i ∈ s, signed sign (u i) ≤ r) :
    extreme sign u s ≤ r :=
  csSup_le (hs.image _) (by rintro _ ⟨i,hi,rfl⟩; exact h i hi)

private theorem extreme_mono {J : Type*} (sign : Bool) (u : L2 J) {s t : Set J}
    (hs : s.Nonempty) (h : s ⊆ t) : extreme sign u s ≤ extreme sign u t :=
  extreme_le sign u hs fun _ hi => signed_le_extreme sign u (h hi)

private theorem extreme_nonneg {J : Type*} (sign : Bool) (u : L2 J) {s : Set J}
    (hs : s.Infinite) : 0 ≤ extreme sign u s := by
  by_contra! hn
  obtain ⟨j,hjs,hsmall⟩ := (hs.diff (finite_large_coordinates u (neg_pos.mpr hn))).nonempty
  have h := signed_le_extreme sign u hjs
  change ¬ -extreme sign u s ≤ |u j| at hsmall
  have hl := neg_abs_le (signed sign (u j))
  rw [abs_signed] at hl
  linarith [lt_of_not_ge hsmall]

private theorem tendsto_extreme_diff {J : Type*} (sign : Bool) (u : ℕ → L2 J)
    {s d : Set J} (hs : s.Infinite) (hd : d.Finite)
    (hu : ∀ j ∈ d, Tendsto (fun n => u n j) atTop (𝓝 0)) {a : ℝ}
    (h : Tendsto (fun n => extreme sign (u n) s) atTop (𝓝 a)) :
    Tendsto (fun n => extreme sign (u n) (s \ d)) atTop (𝓝 a) := by
  apply h.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hdif := hs.diff hd
  filter_upwards [hd.eventually_all.mpr fun j hj =>
    small_abs_eventually (hu j hj) (show 0 < ε/2 by positivity)] with n hn
  have hm := extreme_mono sign (u n) hdif.nonempty diff_subset
  have hpos := extreme_nonneg sign (u n) hdif
  have hle : extreme sign (u n) s ≤ extreme sign (u n) (s \ d) + ε/2 := by
    apply extreme_le sign (u n) hs.nonempty
    intro j hj
    by_cases hdj : j ∈ d
    · have h := le_abs_self (signed sign (u n j))
      rw [abs_signed] at h
      linarith [hn j hdj]
    · exact (signed_le_extreme sign (u n) (show j ∈ s \ d from ⟨hj,hdj⟩)).trans
        (by linarith)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hm)]
  linarith

/-- Columns with infinitely many predecessors, the domain of the two
row-coefficient limit functions in the manuscript. -/
abbrev InfiniteColumns (I : Type*) [LinearOrder I] [OrderBot I] :=
  {j : OmittedColumn.Columns I // (Iio j.val).Infinite}

def rightOf (i : I) : Set (OmittedColumn.Columns I) := {j | i < j.val}

private theorem rightOf_infinite (i : I) : (rightOf i).Infinite := by
  have h : Subtype.val '' rightOf i = Ioi i := by
    ext j
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hj
    · intro hj
      exact ⟨⟨j,bot_lt_of_lt hj⟩,hj,rfl⟩
  intro hf
  exact Set.Ioi_infinite i (h ▸ hf.image Subtype.val)

private abbrev Tests (I : Type*) [LinearOrder I] [OrderBot I] :=
  Unit ⊕ ((I ⊕ InfiniteColumns I) × Bool)

private def tests (x : OmittedColumn.Space I) : Tests I → ℝ
  | .inl _ => OmittedColumn.q I x
  | .inr (.inl i, sign) => extreme sign x.snd (rightOf i)
  | .inr (.inr j, sign) => extreme sign x.fst (Iio j.val.val)

private theorem tests_bounds (x : OmittedColumn.Space I) (t : Tests I) :
    tests x t ∈ Icc 0 (2 * ‖x‖) := by
  rcases t with _ | ⟨i | j, sign⟩
  · exact ⟨apply_nonneg _ _, OmittedColumn.q_le I x⟩
  · refine ⟨extreme_nonneg _ _ (rightOf_infinite i), ?_⟩
    exact (extreme_le _ _ (rightOf_infinite i).nonempty fun j _ =>
      signed_le_norm sign x.snd j).trans ((WithLp.norm_snd_le _ x).trans (by linarith [norm_nonneg x]))
  · refine ⟨extreme_nonneg _ _ j.property, ?_⟩
    exact (extreme_le _ _ j.property.nonempty fun i _ =>
      signed_le_norm sign x.fst i).trans ((WithLp.norm_fst_le _ x).trans (by linarith [norm_nonneg x]))

/-- Signed extrema and their common subsequence, before computing the
seminorm after addition of a fixed vector. -/
structure Limits (z : ℕ → OmittedColumn.Space I) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  κ : ℝ
  b : I → Bool → ℝ
  a : InfiniteColumns I → Bool → ℝ
  q_tendsto : Tendsto (fun n => OmittedColumn.q I (z (subseq n))) atTop (𝓝 κ)
  b_tendsto (i : I) (sign : Bool) :
    Tendsto (fun n => extreme sign (z (subseq n)).snd (rightOf i)) atTop (𝓝 (b i sign))
  a_tendsto (j : InfiniteColumns I) (sign : Bool) :
    Tendsto (fun n => extreme sign (z (subseq n)).fst (Iio j.val.val)) atTop (𝓝 (a j sign))

theorem exists_limits [Countable I] {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z) :
    Nonempty (Limits z) := by
  obtain ⟨C,hC⟩ := hz.norm_bounded
  let box : Set (Tests I → ℝ) := Set.pi Set.univ (fun _ => Icc 0 (2*C))
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem (n : ℕ) : tests (z n) ∈ box := by
    intro i _
    exact ⟨(tests_bounds (z n) i).1, (tests_bounds (z n) i).2.trans (by linarith [hC n])⟩
  obtain ⟨l,_,φ,hφ,ht⟩ := hb.tendsto_subseq hmem
  exact ⟨{
    subseq := φ
    strictMono := hφ
    κ := l (.inl ())
    b := fun i s => l (.inr (.inl i,s))
    a := fun j s => l (.inr (.inr j,s))
    q_tendsto := tendsto_pi_nhds.mp ht (.inl ())
    b_tendsto := fun i s => tendsto_pi_nhds.mp ht (.inr (.inl i,s))
    a_tendsto := fun j s => tendsto_pi_nhds.mp ht (.inr (.inr j,s)) }⟩

theorem Limits.b_antitone {z : ℕ → OmittedColumn.Space I} (L : Limits z) (sign : Bool) :
    Antitone (fun i => L.b i sign) := by
  intro i k h
  exact le_of_tendsto_of_tendsto' (L.b_tendsto k sign) (L.b_tendsto i sign) fun n =>
    extreme_mono _ _ (rightOf_infinite k).nonempty fun _ hj => h.trans_lt hj

omit [NoMaxOrder I] in
theorem Limits.a_monotone {z : ℕ → OmittedColumn.Space I} (L : Limits z) (sign : Bool) :
    Monotone (fun j => L.a j sign) := by
  intro j k h
  exact le_of_tendsto_of_tendsto' (L.a_tendsto j sign) (L.a_tendsto k sign) fun n =>
    extreme_mono _ _ j.property.nonempty fun _ hi => hi.trans_le h

private theorem signed_add (sign : Bool) (a b : ℝ) :
    signed sign (a+b) = signed sign a + signed sign b := by
  cases sign <;> simp [signed, add_comm]

private theorem abs_le_of_signed_le {a b : ℝ} (h : ∀ sign : Bool, signed sign a ≤ b) :
    |a| ≤ b := by
  exact abs_le.mpr ⟨by have := h false; simp [signed] at this; linarith,
    by simpa [signed] using h true⟩

theorem Limits.b_bounds {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (i : I) (sign : Bool) : 0 ≤ L.b i sign ∧ L.b i sign ≤ L.κ := by
  have hi := (hz.row_tendsto i).comp L.strictMono.tendsto_atTop
  refine ⟨ge_of_tendsto' (L.b_tendsto i sign) fun n => extreme_nonneg _ _ (rightOf_infinite i), ?_⟩
  apply le_of_tendsto_of_tendsto' (L.b_tendsto i sign) (show Tendsto
    (fun n => OmittedColumn.q I (z (L.subseq n)) + |(z (L.subseq n)).fst i|)
    atTop (𝓝 L.κ) by simpa using L.q_tendsto.add hi.abs)
  intro n
  apply extreme_le _ _ (rightOf_infinite i).nonempty
  intro j hj
  have hp : |(z (L.subseq n)).fst i + (z (L.subseq n)).snd j| ≤
      OmittedColumn.q I (z (L.subseq n)) :=
    OmittedColumn.abs_coordinate_le_q I ⟨i,j.val,hj⟩ _
  have ha := abs_sub_le ((z (L.subseq n)).fst i + (z (L.subseq n)).snd j) 0 ((z (L.subseq n)).fst i)
  simp only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at ha
  have hs := le_abs_self (signed sign ((z (L.subseq n)).snd j))
  rw [abs_signed] at hs
  linarith

omit [NoMaxOrder I] in
theorem Limits.a_bounds {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (j : InfiniteColumns I) (sign : Bool) : 0 ≤ L.a j sign ∧ L.a j sign ≤ L.κ := by
  have hj := (hz.col_tendsto j.val).comp L.strictMono.tendsto_atTop
  refine ⟨ge_of_tendsto' (L.a_tendsto j sign) fun n => extreme_nonneg _ _ j.property, ?_⟩
  apply le_of_tendsto_of_tendsto' (L.a_tendsto j sign) (show Tendsto
    (fun n => OmittedColumn.q I (z (L.subseq n)) + |(z (L.subseq n)).snd j.val|)
    atTop (𝓝 L.κ) by simpa using L.q_tendsto.add hj.abs)
  intro n
  apply extreme_le _ _ j.property.nonempty
  intro i hi
  have hp : |(z (L.subseq n)).fst i + (z (L.subseq n)).snd j.val| ≤
      OmittedColumn.q I (z (L.subseq n)) :=
    OmittedColumn.abs_coordinate_le_q I ⟨i,j.val.val,hi⟩ _
  have ha := abs_sub_le ((z (L.subseq n)).fst i + (z (L.subseq n)).snd j.val) 0 ((z (L.subseq n)).snd j.val)
  simp only [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at ha
  have hs := le_abs_self (signed sign ((z (L.subseq n)).fst i))
  rw [abs_signed] at hs
  linarith

private abbrev Mixed (I : Type*) [LinearOrder I] [OrderBot I] :=
  (I ⊕ InfiniteColumns I) × Bool

private def mixed {z : ℕ → OmittedColumn.Space I} (L : Limits z) (s : OmittedColumn.Space I) :
    Mixed I → ℝ
  | (.inl i, sign) => signed sign (s.fst i) + L.b i sign
  | (.inr j, sign) => signed sign (s.snd j.val) + L.a j sign

/-- The maximum of the fixed-pair, escaping-pair, and mixed contributions.
The mixed supremum uses signed upper extremes in the two signs. -/
def limitQ {z : ℕ → OmittedColumn.Space I} (L : Limits z) (s : OmittedColumn.Space I) : ℝ :=
  max (max (OmittedColumn.q I s) L.κ) (⨆ t, mixed L s t)

private theorem mixed_le_limitQ {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (s : OmittedColumn.Space I) (t : Mixed I) :
    mixed L s t ≤ limitQ L s := by
  apply le_max_of_le_right
  apply le_ciSup
  refine ⟨‖s‖ + L.κ, ?_⟩
  rintro _ ⟨⟨i | j,sign⟩,rfl⟩
  · exact add_le_add ((signed_le_norm _ _ _).trans (WithLp.norm_fst_le _ s))
      (L.b_bounds hz i sign).2
  · exact add_le_add ((signed_le_norm _ _ _).trans (WithLp.norm_snd_le _ s))
      (L.a_bounds hz j sign).2

/-- The manuscript's maximum, with the signs indexed by Bool. A signed
negative extreme represents the lower coefficient bound. -/
def profileQ (κ : ℝ) (b : I → Bool → ℝ) (a : InfiniteColumns I → Bool → ℝ)
    (s : OmittedColumn.Space I) : ℝ :=
  max (max (OmittedColumn.q I s) κ)
    (max (⨆ (i : I) (sign : Bool), |s.fst i + signed sign (b i sign)|)
      (⨆ (j : InfiniteColumns I) (sign : Bool), |s.snd j.val + signed sign (a j sign)|))

/-- The two mixed terms can also be read exactly as the absolute-value
suprema in the manuscript. When there are no infinite columns their
supremum contributes zero. -/
theorem limitQ_eq_abs {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (s : OmittedColumn.Space I) :
    limitQ L s = profileQ L.κ L.b L.a s := by
  unfold profileQ
  have hrow (i : I) (sign : Bool) :
      |s.fst i + signed sign (L.b i sign)| ≤ limitQ L s := by
    apply abs_le_of_signed_le
    intro t
    cases sign <;> cases t <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, neg_add, neg_neg]
    · have h := mixed_le_limitQ hz L s (.inl i,false)
      simpa [mixed, signed, sub_eq_add_neg] using h
    · have h := mixed_le_limitQ hz L s (.inl i,true)
      change s.fst i + L.b i true ≤ _ at h
      linarith [(L.b_bounds hz i false).1, (L.b_bounds hz i true).1]
    · have h := mixed_le_limitQ hz L s (.inl i,false)
      change -s.fst i + L.b i false ≤ _ at h
      linarith [(L.b_bounds hz i false).1, (L.b_bounds hz i true).1]
    · exact mixed_le_limitQ hz L s (.inl i,true)
  have hcol (j : InfiniteColumns I) (sign : Bool) :
      |s.snd j.val + signed sign (L.a j sign)| ≤ limitQ L s := by
    apply abs_le_of_signed_le
    intro t
    cases sign <;> cases t <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, neg_add, neg_neg]
    · have h := mixed_le_limitQ hz L s (.inr j,false)
      simpa [mixed, signed, sub_eq_add_neg] using h
    · have h := mixed_le_limitQ hz L s (.inr j,true)
      change s.snd j.val + L.a j true ≤ _ at h
      linarith [(L.a_bounds hz j false).1, (L.a_bounds hz j true).1]
    · have h := mixed_le_limitQ hz L s (.inr j,false)
      change -s.snd j.val + L.a j false ≤ _ at h
      linarith [(L.a_bounds hz j false).1, (L.a_bounds hz j true).1]
    · exact mixed_le_limitQ hz L s (.inr j,true)
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply ciSup_le
    rintro ⟨i | j,sign⟩
    · apply le_max_of_le_right
      apply le_max_of_le_left
      have hb (k : I) (t : Bool) : |s.fst k + signed t (L.b k t)| ≤ ‖s‖ + L.κ := by
        apply (abs_add_le _ _).trans
        rw [abs_signed, abs_of_nonneg (L.b_bounds hz k t).1]
        exact add_le_add ((abs_apply_le _ _).trans (WithLp.norm_fst_le _ s)) (L.b_bounds hz k t).2
      have hb₁ : BddAbove (range fun k : I =>
          ⨆ t : Bool, |s.fst k + signed t (L.b k t)|) := by
        refine ⟨‖s‖ + L.κ, ?_⟩
        rintro _ ⟨k,rfl⟩
        exact ciSup_le (hb k)
      have hb₂ : BddAbove (range fun t : Bool => |s.fst i + signed t (L.b i t)|) := by
        refine ⟨‖s‖ + L.κ, ?_⟩
        rintro _ ⟨t,rfl⟩
        exact hb i t
      refine le_trans ?_ ((le_ciSup hb₂ sign).trans (le_ciSup hb₁ i))
      cases sign <;> simp only [mixed, signed, Bool.false_eq_true, ↓reduceIte]
      · exact neg_le_abs (s.fst i + -L.b i false) |>.trans' (by ring_nf; rfl)
      · exact le_abs_self _
    · letI : Nonempty (InfiniteColumns I) := ⟨j⟩
      apply le_max_of_le_right
      apply le_max_of_le_right
      have hb (k : InfiniteColumns I) (t : Bool) : |s.snd k.val + signed t (L.a k t)| ≤ ‖s‖ + L.κ := by
        apply (abs_add_le _ _).trans
        rw [abs_signed, abs_of_nonneg (L.a_bounds hz k t).1]
        exact add_le_add ((abs_apply_le _ _).trans (WithLp.norm_snd_le _ s)) (L.a_bounds hz k t).2
      have hb₁ : BddAbove (range fun k : InfiniteColumns I =>
          ⨆ t : Bool, |s.snd k.val + signed t (L.a k t)|) := by
        refine ⟨‖s‖ + L.κ, ?_⟩
        rintro _ ⟨k,rfl⟩
        exact ciSup_le (hb k)
      have hb₂ : BddAbove (range fun t : Bool => |s.snd j.val + signed t (L.a j t)|) := by
        refine ⟨‖s‖ + L.κ, ?_⟩
        rintro _ ⟨t,rfl⟩
        exact hb j t
      refine le_trans ?_ ((le_ciSup hb₂ sign).trans (le_ciSup hb₁ j))
      cases sign <;> simp only [mixed, signed, Bool.false_eq_true, ↓reduceIte]
      · exact neg_le_abs (s.snd j.val + -L.a j false) |>.trans' (by ring_nf; rfl)
      · exact le_abs_self _
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact ciSup_le fun i => ciSup_le (hrow i)
    · cases isEmpty_or_nonempty (InfiniteColumns I) with
      | inl h =>
        letI := h
        rw [iSup, Set.range_eq_empty, Real.sSup_empty]
        exact (apply_nonneg (OmittedColumn.q I) s).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      | inr h =>
        letI := h
        exact ciSup_le fun j => ciSup_le (hcol j)

private theorem signed_le_abs (sign : Bool) (a : ℝ) : signed sign a ≤ |a| :=
  (le_abs_self _).trans_eq (abs_signed _ _)

omit [NoMaxOrder I] in
private theorem norm_q_pair_bdd (x : OmittedColumn.Space I) :
    BddAbove (range fun p : CellGraph.Cell I => |OmittedColumn.coordinate I p x|) := by
  refine ⟨OmittedColumn.q I x, ?_⟩
  rintro _ ⟨p,rfl⟩
  exact OmittedColumn.abs_coordinate_le_q I p x

private theorem eventual_lt_mixed {J : Type*} (sign : Bool) (s : L2 J) (u : ℕ → L2 J)
    {tail : Set J} (hs : tail.Infinite) (hu : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 0))
    {a limit : ℝ} {e f : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hl : Tendsto (fun n => extreme sign (u n) tail) atTop (𝓝 limit))
    (hf : ∀ n j, j ∈ tail → signed sign (a + e n + s j + u n j) ≤ f n)
    {r : ℝ} (hr : r < signed sign a + limit) :
    ∀ᶠ n in atTop, r < f n := by
  let ε := (signed sign a + limit - r) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let large : Set J := {j | ε ≤ |s j|}
  have hlarge : large.Finite := finite_large_coordinates s hε
  have ht := tendsto_extreme_diff sign u hs hlarge (fun j _ => hu j) hl
  have htl : limit - ε < limit := by linarith
  filter_upwards [small_abs_eventually he hε, ht.eventually_const_lt htl] with n hen htn
  have hupp : extreme sign (u n) (tail \ large) ≤ f n + 2*ε - signed sign a := by
    apply extreme_le _ _ (hs.diff hlarge).nonempty
    intro j hj
    have h := hf n j hj.1
    simp only [signed_add] at h
    have hj' : |s j| < ε := lt_of_not_ge hj.2
    have h1 := neg_abs_le (signed sign (s j))
    have h2 := neg_abs_le (signed sign (e n))
    rw [abs_signed] at h1 h2
    linarith
  dsimp [ε] at htn hupp
  linarith

private theorem eventually_lt_limitQ {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (s : OmittedColumn.Space I) {r : ℝ} (hr : r < limitQ L s) :
    ∀ᶠ n in atTop, r < OmittedColumn.q I (s + z (L.subseq n)) := by
  classical
  let w (n : ℕ) := z (L.subseq n)
  have hw : WeaklyNull w := fun x => (hz x).comp L.strictMono.tendsto_atTop
  have hq : Tendsto (fun n => OmittedColumn.q I (w n)) atTop (𝓝 L.κ) := L.q_tendsto
  change r < max (max (OmittedColumn.q I s) L.κ) (⨆ t, mixed L s t) at hr
  rcases lt_max_iff.mp hr with hr | hr
  · rcases lt_max_iff.mp hr with hr | hr
    · obtain ⟨j,hj⟩ := exists_gt (⊥ : I)
      letI : Nonempty (CellGraph.Cell I) := ⟨⟨⊥,j,hj⟩⟩
      rw [OmittedColumn.q_apply, lt_ciSup_iff (norm_q_pair_bdd s)] at hr
      obtain ⟨p,hp⟩ := hr
      let k : OmittedColumn.Columns I := ⟨p.col,bot_lt_of_lt p.row_lt_col⟩
      have h : Tendsto (fun n => |OmittedColumn.coordinate I p (s + w n)|) atTop
          (𝓝 |OmittedColumn.coordinate I p s|) := by
        change Tendsto (fun n => |(s.fst p.row + (w n).fst p.row) +
          (s.snd k + (w n).snd k)|) atTop (𝓝 |s.fst p.row + s.snd k|)
        simpa using ((tendsto_const_nhds.add (hw.row_tendsto p.row)).add
          (tendsto_const_nhds.add (hw.col_tendsto k))).abs
      filter_upwards [h.eventually_const_lt hp] with n hn
      exact hn.trans_le (OmittedColumn.abs_coordinate_le_q I p (s+w n))
    · let ε := (L.κ - r) / 4
      have hε : 0 < ε := by dsimp [ε]; linarith
      let rows : Set I := {i | ε ≤ |s.fst i|}
      let cols : Set (OmittedColumn.Columns I) := {j | ε ≤ |s.snd j|}
      have hfinite : (rows ∪ Subtype.val '' cols).Finite :=
        (finite_large_coordinates s.fst hε).union ((finite_large_coordinates s.snd hε).image _)
      let S := hfinite.toFinset
      have hsmallR (i : I) (hi : i ∉ S) : |s.fst i| < ε :=
        lt_of_not_ge fun h => hi (hfinite.mem_toFinset.mpr (Or.inl h))
      have hsmallC (j : OmittedColumn.Columns I) (hj : j.val ∉ S) : |s.snd j| < ε :=
        lt_of_not_ge fun h => hj (hfinite.mem_toFinset.mpr (Or.inr ⟨j,h,rfl⟩))
      have havoid := tendsto_qAvoid hw S hq
      have hr' : r + 2*ε < L.κ := by dsimp [ε]; linarith
      filter_upwards [havoid.eventually_const_lt hr'] with n hn
      obtain ⟨i, _, hi⟩ := ((Set.Ioi_infinite (⊥ : I)).diff S.finite_toSet).nonempty
      obtain ⟨j, hij, hj⟩ := ((Set.Ioi_infinite i).diff S.finite_toSet).nonempty
      letI : Nonempty {p : CellGraph.Cell I // p.row ∉ S ∧ p.col ∉ S} :=
        ⟨⟨⟨i,j,hij⟩,hi,hj⟩⟩
      have hbound : qAvoid S (w n) ≤ OmittedColumn.q I (s + w n) + 2*ε := by
        unfold qAvoid
        rw [CoordinateSeminorm.seminorm_apply]
        apply ciSup_le
        intro p
        let k : OmittedColumn.Columns I := ⟨p.val.col,bot_lt_of_lt p.val.row_lt_col⟩
        change |(w n).fst p.val.row + (w n).snd k| ≤ _
        have h := OmittedColumn.abs_coordinate_le_q I p.val (s + w n)
        change |(s.fst p.val.row + (w n).fst p.val.row) + (s.snd k + (w n).snd k)| ≤ _ at h
        have hr := hsmallR p.val.row p.property.1
        have hc := hsmallC k p.property.2
        calc
          _ = |((s.fst p.val.row + (w n).fst p.val.row) + (s.snd k + (w n).snd k)) +
            (-(s.fst p.val.row) + -(s.snd k))| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (by
            have habs := abs_add_le (-(s.fst p.val.row)) (-(s.snd k))
            rw [abs_neg,abs_neg] at habs
            linarith)
      linarith
  · have hb : BddAbove (range (mixed L s)) := by
      refine ⟨limitQ L s, ?_⟩
      rintro _ ⟨t,rfl⟩
      exact mixed_le_limitQ hz L s t
    obtain ⟨⟨i | j,sign⟩,hm⟩ := (lt_ciSup_iff hb).mp hr
    · exact eventual_lt_mixed sign s.snd (fun n => (w n).snd) (rightOf_infinite i)
        hw.col_tendsto (hw.row_tendsto i) (L.b_tendsto i sign) (fun n j hj => by
          have h := OmittedColumn.abs_coordinate_le_q I ⟨i,j.val,hj⟩ (s+w n)
          change |(s.fst i + (w n).fst i) + (s.snd j + (w n).snd j)| ≤ _ at h
          rw [add_assoc (s.fst i + (w n).fst i)]
          exact (signed_le_abs _ _).trans h) hm
    · exact eventual_lt_mixed sign s.fst (fun n => (w n).fst) j.property
        hw.row_tendsto (hw.col_tendsto j.val) (L.a_tendsto j sign) (fun n i hi => by
          have h := OmittedColumn.abs_coordinate_le_q I ⟨i,j.val.val,hi⟩ (s+w n)
          change |(s.fst i + (w n).fst i) + (s.snd j.val + (w n).snd j.val)| ≤ _ at h
          rw [add_assoc (s.snd j.val + (w n).snd j.val), add_comm (s.snd j.val + (w n).snd j.val)]
          exact (signed_le_abs _ _).trans h) hm

private theorem eventually_q_le_limitQ {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (s : OmittedColumn.Space I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, OmittedColumn.q I (s + z (L.subseq n)) ≤ limitQ L s + 3*ε := by
  classical
  let w (n : ℕ) := z (L.subseq n)
  have hw : WeaklyNull w := fun x => (hz x).comp L.strictMono.tendsto_atTop
  let rows : Set I := {i | ε ≤ |s.fst i|}
  let cols : Set (OmittedColumn.Columns I) := {j | ε ≤ |s.snd j|}
  have hrows : rows.Finite := finite_large_coordinates s.fst hε
  have hcols : cols.Finite := finite_large_coordinates s.snd hε
  letI : Finite cols := hcols.to_subtype
  let preds (j : OmittedColumn.Columns I) :=
    if (Iio j.val).Finite then Iio j.val else ∅
  have hpreds (j : OmittedColumn.Columns I) : (preds j).Finite := by
    by_cases h : (Iio j.val).Finite <;> simp [preds,h]
  have hbigr : (rows ∪ ⋃ j ∈ cols, preds j).Finite :=
    hrows.union (Finite.Set.finite_biUnion cols preds fun j _ => hpreds j)
  have hrow := hbigr.eventually_all.mpr fun i _ => small_abs_eventually (hw.row_tendsto i) hε
  have hcol := hcols.eventually_all.mpr fun j _ => small_abs_eventually (hw.col_tendsto j) hε
  have htrow : ∀ᶠ n in atTop, ∀ i ∈ rows, ∀ sign : Bool,
      extreme sign (w n).snd (rightOf i) < L.b i sign + ε := by
    apply hrows.eventually_all.mpr
    intro i _
    apply Filter.eventually_all.mpr
    intro sign
    exact (L.b_tendsto i sign).eventually_lt_const (by linarith)
  have hA : {j : InfiniteColumns I | j.val ∈ cols}.Finite :=
    hcols.preimage Subtype.val_injective.injOn
  have htcol : ∀ᶠ n in atTop, ∀ j : InfiniteColumns I, j.val ∈ cols → ∀ sign : Bool,
      extreme sign (w n).fst (Iio j.val.val) < L.a j sign + ε := by
    apply hA.eventually_all.mpr
    intro j _
    apply Filter.eventually_all.mpr
    intro sign
    exact (L.a_tendsto j sign).eventually_lt_const (by linarith)
  filter_upwards [hrow,hcol,htrow,htcol,L.q_tendsto.eventually_lt_const
    (show L.κ < L.κ + ε by linarith)] with n hnrow hncol htr htc hnq
  obtain ⟨j,hj⟩ := exists_gt (⊥ : I)
  letI : Nonempty (CellGraph.Cell I) := ⟨⟨⊥,j,hj⟩⟩
  have hqs : OmittedColumn.q I s ≤ limitQ L s :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hκ : L.κ ≤ limitQ L s :=
    (le_max_right _ _).trans (le_max_left _ _)
  rw [OmittedColumn.q_apply]
  apply ciSup_le
  intro p
  let j : OmittedColumn.Columns I := ⟨p.col,bot_lt_of_lt p.row_lt_col⟩
  have hs : |s.fst p.row + s.snd j| ≤ OmittedColumn.q I s :=
    OmittedColumn.abs_coordinate_le_q I p s
  have hws : |(w n).fst p.row + (w n).snd j| ≤ OmittedColumn.q I (w n) :=
    OmittedColumn.abs_coordinate_le_q I p (w n)
  change |(s.fst p.row + (w n).fst p.row) + (s.snd j + (w n).snd j)| ≤ _
  by_cases hr : p.row ∈ rows
  · have hwrow := hnrow p.row (Or.inl hr)
    by_cases hc : j ∈ cols
    · have hwcol := hncol j hc
      rw [show (s.fst p.row + (w n).fst p.row) + (s.snd j + (w n).snd j) =
        (s.fst p.row + s.snd j) + ((w n).fst p.row + (w n).snd j) by ring]
      exact (abs_add_le _ _).trans (by linarith [abs_add_le ((w n).fst p.row) ((w n).snd j)])
    · have hscol : |s.snd j| < ε := lt_of_not_ge hc
      apply abs_le_of_signed_le
      intro sign
      simp only [signed_add]
      have ht := (signed_le_extreme sign (w n).snd
        (show j ∈ rightOf p.row from p.row_lt_col)).trans_lt (htr p.row hr sign)
      have hm := mixed_le_limitQ hz L s (.inl p.row,sign)
      change signed sign (s.fst p.row) + L.b p.row sign ≤ _ at hm
      linarith [signed_le_abs sign ((w n).fst p.row), signed_le_abs sign (s.snd j)]
  · have hsrow : |s.fst p.row| < ε := lt_of_not_ge hr
    by_cases hc : j ∈ cols
    · have hwcol := hncol j hc
      by_cases hf : (Iio j.val).Finite
      · have hp : p.row ∈ preds j := by
          simpa [preds,hf] using p.row_lt_col
        have hwrow := hnrow p.row (Or.inr (Set.mem_iUnion₂.mpr ⟨j,hc,hp⟩))
        rw [show (s.fst p.row + (w n).fst p.row) + (s.snd j + (w n).snd j) =
          (s.fst p.row + s.snd j) + ((w n).fst p.row + (w n).snd j) by ring]
        exact (abs_add_le _ _).trans (by linarith [abs_add_le ((w n).fst p.row) ((w n).snd j)])
      · let k : InfiniteColumns I := ⟨j,hf⟩
        apply abs_le_of_signed_le
        intro sign
        simp only [signed_add]
        have ht := (signed_le_extreme sign (w n).fst (show p.row ∈ Iio j.val from
          p.row_lt_col)).trans_lt (htc k hc sign)
        have hm := mixed_le_limitQ hz L s (.inr k,sign)
        change signed sign (s.snd j) + L.a k sign ≤ _ at hm
        linarith [signed_le_abs sign ((w n).snd j), signed_le_abs sign (s.fst p.row)]
    · have hscol : |s.snd j| < ε := lt_of_not_ge hc
      rw [show (s.fst p.row + (w n).fst p.row) + (s.snd j + (w n).snd j) =
        ((w n).fst p.row + (w n).snd j) + (s.fst p.row + s.snd j) by ring]
      exact (abs_add_le _ _).trans (by linarith [abs_add_le (s.fst p.row) (s.snd j)])

/-- The subsequential limit of the translated ordered-pair seminorm.
A single subsequence serves every translated vector. -/
theorem Limits.tendsto_translate {z : ℕ → OmittedColumn.Space I} (hz : WeaklyNull z)
    (L : Limits z) (s : OmittedColumn.Space I) :
    Tendsto (fun n => OmittedColumn.q I (s + z (L.subseq n))) atTop (𝓝 (limitQ L s)) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => eventually_lt_limitQ hz L s hr, fun r hr => ?_⟩
  have hε : 0 < (r - limitQ L s) / 4 := by linarith
  filter_upwards [eventually_q_le_limitQ hz L s hε] with n hn
  linarith

theorem extreme_true {J : Type*} (u : L2 J) (s : Set J) :
    extreme true u s = sSup ((fun j => u j) '' s) := by
  simp [extreme,signed]

theorem extreme_false {J : Type*} (u : L2 J) (s : Set J) :
    extreme false u s = -sInf ((fun j => u j) '' s) := by
  rw [extreme, ← Real.sSup_neg, ← Set.image_neg_eq_neg, Set.image_image]
  simp [signed]

theorem q_le_sqrt_two_mul_norm (s : OmittedColumn.Space I) :
    OmittedColumn.q I s ≤ Real.sqrt 2 * ‖s‖ := by
  obtain ⟨j,hj⟩ := exists_gt (⊥ : I)
  letI : Nonempty (CellGraph.Cell I) := ⟨⟨⊥,j,hj⟩⟩
  rw [OmittedColumn.q_apply]
  apply ciSup_le
  intro p
  let j : OmittedColumn.Columns I := ⟨p.col,bot_lt_of_lt p.row_lt_col⟩
  change |s.fst p.row + s.snd j| ≤ _
  refine (abs_add_le _ _).trans
    ((add_le_add (abs_apply_le s.fst p.row) (abs_apply_le s.snd j)).trans ?_)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg (‖s.fst‖ - ‖s.snd‖)]

theorem Limits.bounds_of_norm_limit {z : ℕ → OmittedColumn.Space I} (L : Limits z)
    {v : ℕ → ℝ} {r : ℝ} (hv : Tendsto v atTop (𝓝 r))
    (h : ∀ n, ‖z (L.subseq n)‖ ≤ v n) :
    0 ≤ L.κ ∧ L.κ ≤ Real.sqrt 2 * r ∧
      (∀ i sign, L.b i sign ≤ r) ∧ (∀ j sign, L.a j sign ≤ r) := by
  refine ⟨ge_of_tendsto' L.q_tendsto fun _ => apply_nonneg _ _, ?_, ?_, ?_⟩
  · apply le_of_tendsto_of_tendsto' L.q_tendsto (tendsto_const_nhds.mul hv)
    intro n
    exact (q_le_sqrt_two_mul_norm _).trans (mul_le_mul_of_nonneg_left (h n) (by positivity))
  · intro i sign
    apply le_of_tendsto_of_tendsto' (L.b_tendsto i sign) hv
    intro n
    apply extreme_le _ _ (rightOf_infinite i).nonempty
    intro j _
    exact (signed_le_norm _ _ j).trans ((WithLp.norm_snd_le _ _).trans (h n))
  · intro j sign
    apply le_of_tendsto_of_tendsto' (L.a_tendsto j sign) hv
    intro n
    apply extreme_le _ _ j.property.nonempty
    intro i _
    exact (signed_le_norm _ _ i).trans ((WithLp.norm_fst_le _ _).trans (h n))

/-- The weak-pair limit lemma. The same strictly increasing subsequence
gives all the extrema and the asserted limit for every translate. -/
theorem exists_translated_limits [Countable I] {z : ℕ → OmittedColumn.Space I}
    (hz : WeaklyNull z) :
    ∃ L : Limits z, ∀ s : OmittedColumn.Space I,
      Tendsto (fun n => OmittedColumn.q I (s + z (L.subseq n))) atTop
        (𝓝 (profileQ L.κ L.b L.a s)) := by
  obtain ⟨L⟩ := exists_limits hz
  refine ⟨L,fun s => ?_⟩
  rw [← limitQ_eq_abs hz L s]
  exact L.tendsto_translate hz s

end
end YTheoryNIP.WeakPairLimit
