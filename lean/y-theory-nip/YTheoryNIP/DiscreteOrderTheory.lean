import YTheoryNIP.Lemma37
import Mathlib.Data.Set.Card

/-! Finite back-and-forth for discrete linear orders with a least point and no last point. -/

namespace YTheoryNIP.DiscreteOrderTheory

open Order Function FirstOrder OrderPresentation
open scoped FirstOrder ENat

private abbrev step {I : Type*} [Preorder I] [SuccOrder I] (k : ℕ) : I → I :=
  Order.succ^[k]

section Iterates
variable {I : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]

omit [OrderBot I] in
private theorem step_strict (k : ℕ) : StrictMono (step (I := I) k) :=
  Order.succ_strictMono.iterate _

omit [OrderBot I] [NoMaxOrder I] in
private theorem add_step (k m : ℕ) (x : I) : step (k + m) x = step k (step m x) :=
  Function.iterate_add_apply _ _ _ _

omit [OrderBot I] [NoMaxOrder I] in
private theorem step_succ (k : ℕ) (x : I) : step (k + 1) x = succ (step k x) :=
  Function.iterate_succ_apply' _ _ _

omit [OrderBot I] [NoMaxOrder I] in
private theorem step_mono_index (x : I) : Monotone (fun k => step k x) :=
  monotone_nat_of_le_succ fun k => by rw [step_succ]; exact le_succ _

omit [OrderBot I] [NoMaxOrder I] in
private theorem le_step (k : ℕ) (x : I) : x ≤ step k x :=
  step_mono_index x (Nat.zero_le k)

omit [OrderBot I] in
private theorem lt_step {k : ℕ} (hk : 0 < k) (x : I) : x < step k x :=
  (lt_succ x).trans_le (step_mono_index x hk)

omit [OrderBot I] in
private theorem lt_iff_next_le (k : ℕ) (x y : I) : step k x < y ↔ step (k + 1) x ≤ y := by
  rw [step_succ]
  exact ⟨succ_le_of_lt, (lt_succ _).trans_le⟩

omit [OrderBot I] in
private theorem exists_step_eq {x y : I} {k : ℕ} (h₀ : x ≤ y) (h₁ : y ≤ step k x) :
    ∃ m ≤ k, step m x = y := by
  induction k with
  | zero => exact ⟨0, le_rfl, h₁.antisymm h₀ |>.symm⟩
  | succ k ih =>
    by_cases hy : y ≤ step k x
    · obtain ⟨m, hm, he⟩ := ih hy
      exact ⟨m, hm.trans (Nat.le_succ _), he⟩
    · exact ⟨k + 1, le_rfl, ((lt_iff_next_le k x y).mp (lt_of_not_ge hy)).antisymm h₁⟩

private theorem exists_step_preimage
    (pred : ∀ x : I, ⊥ < x → ∃ y, succ y = x) {x : I} {k : ℕ}
    (h : step k (⊥ : I) ≤ x) : ∃ y, step k y = x := by
  induction k generalizing x with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    rw [step_succ] at h
    obtain ⟨y, hy⟩ := pred x ((bot_le.trans_lt (lt_succ _)).trans_le h)
    have hb : step k (⊥ : I) ≤ y := Order.succ_strictMono.le_iff_le.mp (hy ▸ h)
    obtain ⟨z, hz⟩ := ih hb
    exact ⟨z, by rw [step_succ, hz, hy]⟩

omit [OrderBot I] in
private theorem shift_le {m k : ℕ} (h : m ≤ k) (x y : I) :
    step k x ≤ step m y ↔ step (k - m) x ≤ y := by
  have he : step k x = step m (step (k - m) x) := by
    rw [← add_step, Nat.add_sub_of_le h]
  rw [he, (step_strict m).le_iff_le]

omit [OrderBot I] in
private theorem le_shift {m k : ℕ} (h : k ≤ m) (x y : I) :
    step k x ≤ step m y ↔ ¬ step (m - k + 1) y ≤ x := by
  rw [← not_lt]
  apply not_congr
  have he : step m y = step k (step (m - k) y) := by
    rw [← add_step, Nat.add_sub_of_le h]
  rw [he, (step_strict k).lt_iff_lt, lt_iff_next_le]

end Iterates

section Match
variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J] [SuccOrder J]

private def names {I : Type*} [Bot I] {n : ℕ} (a : Fin n → I) : Option (Fin n) → I :=
  fun i => i.elim ⊥ a

/-- The same comparisons of finite successor offsets, with the least point named in both orders. -/
def Match {n : ℕ} (N : ℕ) (a : Fin n → I) (b : Fin n → J) : Prop :=
  ∀ i j k, k ≤ N → (step k (names a i) ≤ names a j ↔ step k (names b i) ≤ names b j)

omit [NoMaxOrder I] [NoMaxOrder J] in
private theorem Match.symm {n N : ℕ} {a : Fin n → I} {b : Fin n → J} (h : Match N a b) :
    Match N b a := fun i j k hk => (h i j k hk).symm

omit [NoMaxOrder I] [NoMaxOrder J] in
private theorem Match.mono {n N M : ℕ} {a : Fin n → I} {b : Fin n → J}
    (h : Match N a b) (hm : M ≤ N) : Match M a b :=
  fun i j k hk => h i j k (hk.trans hm)

private theorem Match.shift {n N : ℕ} {a : Fin n → I} {b : Fin n → J}
    (h : Match N a b) (i j : Option (Fin n)) (k m : ℕ)
    (hk : k + 1 ≤ N) (hm : m + 1 ≤ N) :
    step k (names a i) ≤ step m (names a j) ↔
      step k (names b i) ≤ step m (names b j) := by
  by_cases hmk : m ≤ k
  · rw [shift_le hmk, shift_le hmk]
    exact h i j (k - m) (by omega)
  · rw [le_shift (by omega : k ≤ m), le_shift (by omega : k ≤ m)]
    exact not_congr (h j i (m - k + 1) (by omega))

private theorem extendMatch_exact {n N : ℕ} {a : Fin n → I} {b : Fin n → J}
    (hN : 0 < N) (h : Match (2 * N) a b) (pred : ∀ y : J, ⊥ < y → ∃ z, succ z = y) (x : I) :
    ∃ y, Match N (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  suffices ∃ y : J, ∀ i : Option (Fin n), ∀ k ≤ N,
      (step k (names a i) ≤ x ↔ step k (names b i) ≤ y) ∧
      (step k x ≤ names a i ↔ step k y ≤ names b i) by
    obtain ⟨y, hy⟩ := this
    have split (i : Option (Fin (n+1))) :
        (names (Fin.snoc a x) i = x ∧ names (Fin.snoc b y) i = y) ∨
        ∃ j, names (Fin.snoc a x) i = names a j ∧ names (Fin.snoc b y) i = names b j := by
      cases i with
      | none => exact Or.inr ⟨none, rfl, rfl⟩
      | some i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Or.inl (by simp [names])
        · exact Or.inr ⟨some j, by simp [names]⟩
    refine ⟨y, fun i j k hk => ?_⟩
    rcases split i with ⟨hi, hi'⟩ | ⟨i', hi, hi'⟩ <;>
      rcases split j with ⟨hj, hj'⟩ | ⟨j', hj, hj'⟩ <;> rw [hi, hi', hj, hj']
    · cases k with
      | zero => exact iff_of_true le_rfl le_rfl
      | succ k =>
        have hx : x < step (k + 1) x := (le_step k x).trans_lt (by rw [step_succ]; exact lt_succ _)
        have hy : y < step (k + 1) y := (le_step k y).trans_lt (by rw [step_succ]; exact lt_succ _)
        exact iff_of_false hx.not_ge hy.not_ge
    · exact (hy j' k hk).2
    · exact (hy i' k hk).1
    · exact h i' j' k (by omega)
  by_cases hleft : ∃ l, names a l ≤ x ∧ x < step N (names a l)
  · obtain ⟨l, hl, hx⟩ := hleft
    obtain ⟨m, hm, rfl⟩ := exists_step_eq hl hx.le
    have hm' : m < N := by
      by_contra! h
      exact hx.not_ge (step_mono_index (names a l) h)
    refine ⟨step m (names b l), fun i k hk => ⟨?_, ?_⟩⟩
    · exact h.shift i l k m (by omega) (by omega)
    · rw [← add_step, ← add_step]
      exact h l i (k + m) (by omega)
  by_cases hright : ∃ r, x ≤ names a r ∧ names a r < step N x
  · obtain ⟨r, hr, hx⟩ := hright
    obtain ⟨m, hm, hm₀⟩ := exists_step_eq hr hx.le
    have hm' : m < N := by
      by_contra! h
      exact hx.not_ge (hm₀ ▸ step_mono_index x h)
    have hbot : step m (⊥ : J) ≤ names b r :=
      (h none r m (by omega)).mp (hm₀ ▸ (step_strict m).monotone bot_le)
    obtain ⟨y, hy⟩ := exists_step_preimage pred hbot
    refine ⟨y, fun i k hk => ⟨?_, ?_⟩⟩
    · rw [← (step_strict m).le_iff_le, ← add_step, hm₀]
      rw [← (step_strict (I := J) m).le_iff_le, ← add_step, hy]
      exact h i r (m + k) (by omega)
    · rw [← (step_strict m).le_iff_le, ← add_step, Nat.add_comm m k, add_step, hm₀]
      rw [← (step_strict (I := J) m).le_iff_le, ← add_step, Nat.add_comm m k, add_step, hy]
      exact h.shift r i k m (by omega) (by omega)
  let s : Finset (Option (Fin n)) := Finset.univ.filter fun i => names a i ≤ x
  have hs : s.Nonempty := ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le⟩⟩
  obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image s (names a) hs
  have hlx : names a l ≤ x := (Finset.mem_filter.mp hl).2
  have hfarLeft (i : Option (Fin n)) (hi : names a i ≤ x) : step N (names a i) ≤ x :=
    le_of_not_gt fun hn => hleft ⟨i, hi, hn⟩
  have hfarRight (i : Option (Fin n)) (hi : x ≤ names a i) : step N x ≤ names a i :=
    le_of_not_gt fun hn => hright ⟨i, hi, hn⟩
  let y := step N (names b l)
  refine ⟨y, fun i k hk => ?_⟩
  by_cases hi : names a i ≤ x
  · have hil : names b i ≤ names b l :=
      (h i l 0 (by omega)).mp (hlmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have hit : names b i < y := hil.trans_lt (lt_step hN _)
    have hix : names a i < x := (lt_step hN _).trans_le (hfarLeft i hi)
    exact ⟨iff_of_true ((step_mono_index _ hk).trans (hfarLeft i hi))
        (((step_strict k).monotone hil).trans (step_mono_index _ hk)),
      iff_of_false (fun he => hix.not_ge ((le_step k x).trans he))
        (fun he => hit.not_ge ((le_step k _).trans he))⟩
  · have hx : x < names a i := lt_of_not_ge hi
    have hfar : step (2 * N) (names a l) ≤ names a i := by
      rw [two_mul, add_step]
      exact ((step_strict N).monotone (hfarLeft l hlx)).trans (hfarRight i hx.le)
    have hyt : step N y ≤ names b i := by
      change step N (step N (names b l)) ≤ names b i
      rw [← add_step, ← two_mul]
      exact (h l i _ le_rfl).mp hfar
    exact ⟨iff_of_false (fun he => hx.not_ge ((le_step k _).trans he))
        (fun he => ((lt_step hN y).trans_le hyt).not_ge ((le_step k _).trans he)),
      iff_of_true ((step_mono_index _ hk).trans (hfarRight i hx.le))
        ((step_mono_index _ hk).trans hyt)⟩

private theorem extendMatch {n N : ℕ} {a : Fin n → I} {b : Fin n → J}
    (h : Match (2 * N + 2) a b) (pred : ∀ y : J, ⊥ < y → ∃ z, succ z = y) (x : I) :
    ∃ y, Match N (Fin.snoc a x) (Fin.snoc b y) := by
  have h' : Match (2 * (N + 1)) a b := by simpa only [Nat.mul_add, Nat.mul_one] using h
  obtain ⟨y, hy⟩ := extendMatch_exact (Nat.succ_pos N) h' pred x
  exact ⟨y, hy.mono (Nat.le_succ N)⟩

private abbrev L := OrderRelativization.orderLanguage
open OrderPowerTypes (realizes FormulaAt)

private theorem term_eq_var {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    ∃ i, t = .var (.inr i) := by
  cases t with
  | var a => cases a with
    | inl x => exact x.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact nomatch f

omit [NoMaxOrder I] [NoMaxOrder J] in
private theorem Match.le_iff {n N : ℕ} {a : Fin n → I} {b : Fin n → J} (h : Match N a b)
    (i j : Fin n) : a i ≤ a j ↔ b i ≤ b j :=
  h (some i) (some j) 0 (Nat.zero_le _)

theorem formula_has_bound (predI : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (predJ : ∀ y : J, ⊥ < y → ∃ z, succ z = y)
    {n : ℕ} (φ : FormulaAt n) :
    ∃ N, ∀ (a : Fin n → I) (b : Fin n → J), Match N a b → (realizes φ a ↔ realizes φ b) := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | equal t u =>
    obtain ⟨i, rfl⟩ := term_eq_var t
    obtain ⟨j, rfl⟩ := term_eq_var u
    refine ⟨0, fun a b h => ?_⟩
    change a i = a j ↔ b i = b j
    rw [le_antisymm_iff, le_antisymm_iff, h.le_iff i j, h.le_iff j i]
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := term_eq_var (ts 0)
    obtain ⟨j, hj⟩ := term_eq_var (ts 1)
    refine ⟨0, fun a b h => ?_⟩
    change (ts 0).realize (Sum.elim default a) < (ts 1).realize (Sum.elim default a) ↔
      (ts 0).realize (Sum.elim default b) < (ts 1).realize (Sum.elim default b)
    rw [hi, hj]
    change a i < a j ↔ b i < b j
    exact lt_iff_not_ge.trans ((not_congr (h.le_iff j i)).trans lt_iff_not_ge.symm)
  | imp φ ψ ihφ ihψ =>
    obtain ⟨N, hN⟩ := ihφ
    obtain ⟨M, hM⟩ := ihψ
    refine ⟨max N M, fun a b h => ?_⟩
    change (realizes φ a → realizes ψ a) ↔ (realizes φ b → realizes ψ b)
    exact (hN _ _ (h.mono (le_max_left _ _))).imp (hM _ _ (h.mono (le_max_right _ _)))
  | all φ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨2 * N + 2, fun a b h => ?_⟩
    change (∀ x, realizes φ (Fin.snoc a x)) ↔ ∀ y, realizes φ (Fin.snoc b y)
    constructor
    · intro ha y
      obtain ⟨x, hx⟩ := extendMatch h.symm predI y
      exact (hN _ _ hx.symm).mp (ha x)
    · intro hb x
      obtain ⟨y, hy⟩ := extendMatch h predJ x
      exact (hN _ _ hy).mpr (hb y)

/-- Preserving the least point and successor preserves the complete type
of every finite tuple in the discrete orders of Lemma `lem:ord`. -/
theorem sameType_of_preserves_bot_succ (f : I ↪o J)
    (hbot : f ⊥ = ⊥) (hsucc : ∀ x, f (succ x) = succ (f x))
    (predI : ∀ x : I, ⊥ < x → ∃ y, succ y = x)
    (predJ : ∀ x : J, ⊥ < x → ∃ y, succ y = x)
    {n : ℕ} (a : Fin n → I) : OrderPowerTypes.SameType a (f ∘ a) := by
  have hnames (i : Option (Fin n)) : f (names a i) = names (f ∘ a) i := by
    cases i
    · exact hbot
    · rfl
  have hstep (k : ℕ) (x : I) : f (step k x) = step k (f x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [step_succ, hsucc, ih, step_succ]
  intro φ
  obtain ⟨N,hN⟩ := formula_has_bound predI predJ φ
  apply hN
  intro i j k hk
  rw [← hnames i, ← hnames j, ← hstep]
  exact f.le_iff_le.symm

/-- The elementary embedding obtained from the finite successor comparisons. -/
def elementaryOfPreservesBotSucc (f : I ↪o J)
    (hbot : f ⊥ = ⊥) (hsucc : ∀ x, f (succ x) = succ (f x))
    (predI : ∀ x : I, ⊥ < x → ∃ y, succ y = x)
    (predJ : ∀ x : J, ⊥ < x → ∃ y, succ y = x) :
    @Language.ElementaryEmbedding L I J (structureOfOrder I) (structureOfOrder J) := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  refine { toFun := f, map_formula' := ?_ }
  intro n φ a
  let ψ : FormulaAt n := Language.BoundedFormula.relabel Sum.inr φ
  have h := sameType_of_preserves_bot_succ f hbot hsucc predI predJ a ψ
  exact (Language.Formula.realize_relabel_sumInr φ).symm.trans
    (h.symm.trans (Language.Formula.realize_relabel_sumInr φ))

end Match

/-- The order conditions in Lemma `lem:ord` imply the complete theory of `(ℕ,<)`. -/
theorem modelsNat_of_discrete {I : Type*} [LinearOrder I] [OrderBot I]
    [NoMaxOrder I] [SuccOrder I] (pred : ∀ y : I, ⊥ < y → ∃ z, succ z = y) :
    ModelsNat I := by
  letI := structureOfOrder I
  change I ⊨ L.completeTheory ℕ
  apply (Language.Theory.model_iff _).mpr
  intro φ hφ
  have predNat (y : ℕ) (hy : ⊥ < y) : ∃ z, succ z = y := by
    cases y with
    | zero => exact (lt_irrefl _ hy).elim
    | succ z => exact ⟨z, rfl⟩
  obtain ⟨N, hN⟩ := formula_has_bound pred predNat φ
  have hmatch : Match N (Fin.elim0 : Fin 0 → I) (Fin.elim0 : Fin 0 → ℕ) := by
    intro i j k hk
    have hi : i = none := Subsingleton.elim _ _
    have hj : j = none := Subsingleton.elim _ _
    subst i
    subst j
    change step k (⊥ : I) ≤ ⊥ ↔ step k (⊥ : ℕ) ≤ ⊥
    cases k with
    | zero => exact iff_of_true le_rfl le_rfl
    | succ k =>
      have hi : (⊥ : I) < step (k + 1) (⊥ : I) := by
        rw [step_succ]
        exact bot_le.trans_lt (lt_succ _)
      have hj : (⊥ : ℕ) < step (k + 1) (⊥ : ℕ) := by
        rw [step_succ]
        exact bot_le.trans_lt (lt_succ _)
      exact iff_of_false hi.not_ge hj.not_ge
  have hn : OrderPowerTypes.realizes φ (Fin.elim0 : Fin 0 → ℕ) := by
    letI := structureOfOrder ℕ
    exact (OrderPowerTypes.realizes_sentence (T := ℕ) φ).mpr
      (Lemma37.nat_models.realize_of_mem φ hφ)
  exact (OrderPowerTypes.realizes_sentence (T := I) φ).mp ((hN _ _ hmatch).mpr hn)

/-! The exact cutoff uses an added bottom point. The number of points
between that point and the first entry is the manuscript's initial gap.
Successor offsets up to (T+1) detect gaps truncated at (T). -/

section Exact

open OrderPowerTypes (FormulaAt realizes)

variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J] [SuccOrder J]

/-- Quantifier rank of a pure strict-order formula, with connectives
taking the maximum and each quantifier adding one. -/
def quantifierRank : {n : ℕ} → FormulaAt n → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .imp p q => max (quantifierRank p) (quantifierRank q)
  | _, .all p => quantifierRank p + 1

private def liftTuple {T : Type*} {n : ℕ} (a : Fin n → T) : Fin n → WithBot T :=
  fun i => (a i : WithBot T)

private theorem liftTuple_snoc {T : Type*} {n : ℕ} (a : Fin n → T) (x : T) :
    liftTuple (Fin.snoc a x) = Fin.snoc (liftTuple a) (x : WithBot T) := by
  funext i
  exact Fin.lastCases (by simp [liftTuple]) (fun _ => by simp [liftTuple]) i

omit [NoMaxOrder I] in
private theorem withBot_pred (p : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (y : WithBot I) (hy : ⊥ < y) : ∃ z, succ z = y := by
  obtain ⟨y,rfl⟩ := WithBot.ne_bot_iff_exists.mp hy.ne'
  by_cases h : y = ⊥
  · exact ⟨⊥, by simp [h]⟩
  · obtain ⟨z,hz⟩ := p y (bot_lt_iff_ne_bot.mpr h)
    exact ⟨(z : WithBot I), by simp [hz]⟩

private theorem extend_lifted {n N : ℕ} {a : Fin n → I} {b : Fin n → J}
    (hN : 0 < N) (h : Match (2 * N) (liftTuple a) (liftTuple b))
    (pred : ∀ y : J, ⊥ < y → ∃ z, succ z = y) (x : I) :
    ∃ y : J, Match N (liftTuple (Fin.snoc a x)) (liftTuple (Fin.snoc b y)) := by
  obtain ⟨z,hz⟩ := extendMatch_exact hN h (withBot_pred pred) (x : WithBot I)
  have hs := hz none (some (Fin.last n)) 1 hN
  simp only [names, Option.elim_none, Option.elim_some, Fin.snoc_last, Function.iterate_one] at hs
  have hn : (⊥ : WithBot J) < z :=
    (lt_succ _).trans_le (hs.mp (WithBot.coe_le_coe.mpr bot_le))
  obtain ⟨y,rfl⟩ := WithBot.ne_bot_iff_exists.mp hn.ne'
  exact ⟨y,by simpa only [liftTuple_snoc] using hz⟩

/-- The rank bound in successor-offset form. Each offset counts from the
preceding named point, including a new point below the old least point. -/
private theorem realizes_of_lifted_match (predI : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (predJ : ∀ y : J, ⊥ < y → ∃ z, succ z = y)
    {n : ℕ} (φ : FormulaAt n) (a : Fin n → I) (b : Fin n → J)
    (h : Match (2 ^ quantifierRank φ) (liftTuple a) (liftTuple b)) :
    realizes φ a ↔ realizes φ b := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  induction φ with
  | falsum => exact Iff.rfl
  | equal t u =>
    obtain ⟨i,rfl⟩ := term_eq_var t
    obtain ⟨j,rfl⟩ := term_eq_var u
    change a i = a j ↔ b i = b j
    have cmp (i j) : a i ≤ a j ↔ b i ≤ b j := by simpa [liftTuple] using h.le_iff i j
    rw [le_antisymm_iff,le_antisymm_iff,cmp i j,cmp j i]
  | rel r ts =>
    cases r
    obtain ⟨i,hi⟩ := term_eq_var (ts 0)
    obtain ⟨j,hj⟩ := term_eq_var (ts 1)
    change (ts 0).realize (Sum.elim default a) < (ts 1).realize (Sum.elim default a) ↔
      (ts 0).realize (Sum.elim default b) < (ts 1).realize (Sum.elim default b)
    rw [hi,hj]
    change a i < a j ↔ b i < b j
    have cmp : a j ≤ a i ↔ b j ≤ b i := by simpa [liftTuple] using h.le_iff j i
    exact lt_iff_not_ge.trans ((not_congr cmp).trans lt_iff_not_ge.symm)
  | imp p q ihp ihq =>
    have hp : 2 ^ quantifierRank p ≤ 2 ^ max (quantifierRank p) (quantifierRank q) :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hq : 2 ^ quantifierRank q ≤ 2 ^ max (quantifierRank p) (quantifierRank q) :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    change (realizes p a → realizes q a) ↔ (realizes p b → realizes q b)
    exact (ihp _ _ (h.mono hp)).imp (ihq _ _ (h.mono hq))
  | all p ih =>
    have h' : Match (2 * 2 ^ quantifierRank p) (liftTuple a) (liftTuple b) := by
      simpa only [quantifierRank, pow_succ, Nat.mul_comm] using h
    have hp : 0 < (2 : ℕ) ^ quantifierRank p := by positivity
    change (∀ x, realizes p (Fin.snoc a x)) ↔ ∀ y, realizes p (Fin.snoc b y)
    constructor
    · intro ha y
      obtain ⟨x,hx⟩ := extend_lifted hp h'.symm predI y
      exact (ih _ _ hx.symm).mp (ha x)
    · intro hb x
      obtain ⟨y,hy⟩ := extend_lifted hp h' predJ x
      exact (ih _ _ hy).mpr (hb y)


private def gapPoints {T : Type*} {n : ℕ} (a : Fin n → T) : Fin (n+1) → WithBot T :=
  Fin.cons ⊥ (liftTuple a)

private theorem gapPoints_strict {T : Type*} [LinearOrder T] {n : ℕ}
    {a : Fin n → T} (ha : StrictMono a) : StrictMono (gapPoints a) := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.cases (fun h => (lt_irrefl _ h).elim) (fun _ _ => WithBot.bot_lt_coe _) j
  · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j h => ?_) j
    exact WithBot.coe_lt_coe.mpr (ha (Fin.succ_lt_succ_iff.mp h))

/-- Compare the initial and successive gaps after capping their extended
cardinalities at `L`. Inserting a new least point makes the initial gap
an open interval whose points are exactly the points below the first entry. -/
def GapMatch {n : ℕ} (L : ℕ) (a : Fin n → I) (b : Fin n → J) : Prop :=
  ∀ i : Fin n, min (Set.Ioo (gapPoints a i.castSucc) (gapPoints a i.succ)).encard (L : ℕ∞) =
    min (Set.Ioo (gapPoints b i.castSucc) (gapPoints b i.succ)).encard (L : ℕ∞)

private theorem encard_gap_bot {T : Type*} [LinearOrder T] (x : T) :
    (Set.Ioo (⊥ : WithBot T) (x : WithBot T)).encard = (Set.Iio x).encard := by
  have hf : Function.Injective (fun y : T => (y : WithBot T)) := WithBot.coe_injective
  rw [← hf.encard_image (Set.Iio x)]
  congr 1
  ext t
  cases t with
  | bot => simp
  | coe t => simp

private theorem encard_gap_coe {T : Type*} [LinearOrder T] (x y : T) :
    (Set.Ioo (x : WithBot T) (y : WithBot T)).encard = (Set.Ioo x y).encard := by
  have hf : Function.Injective (fun z : T => (z : WithBot T)) := WithBot.coe_injective
  rw [← hf.encard_image (Set.Ioo x y)]
  congr 1
  ext t
  cases t with
  | bot => simp
  | coe t => simp

private theorem encard_initial_gap {T : Type*} [LinearOrder T] {n : ℕ}
    (t : Fin (n+1) → T) :
    (Set.Ioo (gapPoints t (0 : Fin (n+1)).castSucc) (gapPoints t (0 : Fin (n+1)).succ)).encard =
      (Set.Iio (t 0)).encard :=
  encard_gap_bot (t 0)

private theorem encard_successive_gap {T : Type*} [LinearOrder T] {n : ℕ}
    (t : Fin (n+1) → T) (i : Fin n) :
    (Set.Ioo (gapPoints t i.succ.castSucc) (gapPoints t i.succ.succ)).encard =
      (Set.Ioo (t i.castSucc) (t i.succ)).encard :=
  encard_gap_coe (t i.castSucc) (t i.succ)

omit [OrderBot I] [NoMaxOrder I] [SuccOrder I] [OrderBot J] [NoMaxOrder J] [SuccOrder J] in
/-- The interval presentation gives the paper's initial and successive
gap counts on the original order. -/
theorem gapMatch_iff_intervals {n L : ℕ} (a : Fin (n+1) → I) (b : Fin (n+1) → J) :
    GapMatch L a b ↔
      min (Set.Iio (a 0)).encard (L : ℕ∞) = min (Set.Iio (b 0)).encard (L : ℕ∞) ∧
      ∀ i : Fin n, min (Set.Ioo (a i.castSucc) (a i.succ)).encard (L : ℕ∞) =
        min (Set.Ioo (b i.castSucc) (b i.succ)).encard (L : ℕ∞) := by
  constructor
  · intro h
    exact ⟨by simpa only [encard_initial_gap] using h 0,fun i => by simpa only [encard_successive_gap] using h i.succ⟩
  · rintro ⟨h₀,h₁⟩ i
    exact Fin.cases (by simpa only [encard_initial_gap] using h₀)
      (fun i => by simpa only [encard_successive_gap] using h₁ i) i

private theorem encard_split {T : Type*} [LinearOrder T] {x y z : T} (hxy : x < y) (hyz : y < z) :
    (Set.Ioo x z).encard = (Set.Ioo x y).encard + (Set.Ioo y z).encard + 1 := by
  have hs : Set.Ioo x z = insert y (Set.Ioo x y ∪ Set.Ioo y z) := by
    ext t
    simp only [Set.mem_Ioo,Set.mem_insert_iff,Set.mem_union]
    rcases lt_trichotomy t y with h | rfl | h <;> simp_all <;> grind
  rw [hs,Set.encard_insert_of_notMem (by simp),Set.encard_union_eq]
  exact Set.disjoint_left.mpr fun _ hx hy => (lt_asymm hx.2 hy.1).elim

private theorem min_add_congr {a b c d L : ℕ∞} (h : min a L = min b L) (h' : min c L = min d L) :
    min (a+c+1) L = min (b+d+1) L := by
  by_cases ha : L ≤ a
  · have hb : L ≤ b := by rwa [min_eq_right ha,eq_comm,min_eq_right_iff] at h
    rw [min_eq_right (ha.trans ((le_self_add (a := a) (b := c)).trans le_self_add)),
      min_eq_right (hb.trans ((le_self_add (a := b) (b := d)).trans le_self_add))]
  by_cases hc : L ≤ c
  · have hd : L ≤ d := by rwa [min_eq_right hc,eq_comm,min_eq_right_iff] at h'
    rw [min_eq_right (hc.trans ((le_add_self (a := c) (b := a)).trans le_self_add)),
      min_eq_right (hd.trans ((le_add_self (a := d) (b := b)).trans le_self_add))]
  have hb : ¬ L ≤ b := fun hb => ha (by rwa [min_eq_right hb,min_eq_right_iff] at h)
  have hd : ¬ L ≤ d := fun hd => hc (by rwa [min_eq_right hd,min_eq_right_iff] at h')
  rw [min_eq_left (le_of_not_ge ha),min_eq_left (le_of_not_ge hb)] at h
  rw [min_eq_left (le_of_not_ge hc),min_eq_left (le_of_not_ge hd)] at h'
  rw [h,h']

omit [OrderBot I] [NoMaxOrder I] [SuccOrder I] [OrderBot J] [NoMaxOrder J] [SuccOrder J] in
private theorem GapMatch.between {n L : ℕ} {a : Fin n → I} {b : Fin n → J}
    (h : GapMatch L a b) (ha : StrictMono a) (hb : StrictMono b) (i j : Fin (n+1)) (hij : i < j) :
    min (Set.Ioo (gapPoints a i) (gapPoints a j)).encard (L : ℕ∞) =
      min (Set.Ioo (gapPoints b i) (gapPoints b j)).encard (L : ℕ∞) := by
  generalize hj : j.val = m
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    let k : Fin n := ⟨j.val - 1,by omega⟩
    have hval : k.val + 1 = j.val := by dsimp [k]; omega
    have hkj : k.succ = j := Fin.ext hval
    have hk : i ≤ k.castSucc := (show i.val ≤ k.val by omega)
    have hklt : k.castSucc < j := (show k.val < j.val by omega)
    have hgap : min (Set.Ioo (gapPoints a k.castSucc) (gapPoints a j)).encard (L : ℕ∞) =
        min (Set.Ioo (gapPoints b k.castSucc) (gapPoints b j)).encard (L : ℕ∞) := by
      rw [← hkj]; exact h k
    rcases lt_or_eq_of_le hk with hik | hik
    · rw [encard_split (gapPoints_strict ha hik) (gapPoints_strict ha hklt),
        encard_split (gapPoints_strict hb hik) (gapPoints_strict hb hklt)]
      exact min_add_congr (ih _ (show k.val < m by omega) _ hik rfl) hgap
    · rw [hik]; exact hgap

private theorem step_lt_iff_encard {T : Type*} [LinearOrder T] [SuccOrder T] [NoMaxOrder T]
    {x y : T} (hxy : x < y) (k : ℕ) :
    step k x < y ↔ (k : ℕ∞) ≤ (Set.Ioo x y).encard := by
  induction k generalizing x with
  | zero => exact iff_of_true hxy (zero_le _)
  | succ k ih =>
    by_cases h : succ x < y
    · have hSet : Set.Ioo x y = insert (succ x) (Set.Ioo (succ x) y) := by
        ext t
        simp only [Set.mem_Ioo,Set.mem_insert_iff]
        constructor
        · intro ht
          rcases lt_or_eq_of_le (succ_le_of_lt ht.1) with hs | he
          · exact Or.inr ⟨hs,ht.2⟩
          · exact Or.inl he.symm
        · rintro (rfl | ht)
          · exact ⟨lt_succ _,h⟩
          · exact ⟨(lt_succ x).trans ht.1,ht.2⟩
      rw [hSet,Set.encard_insert_of_notMem (by simp),show step (k+1) x = step k (succ x) from add_step k 1 x,
        ENat.coe_add,ENat.coe_one,ENat.add_le_add_iff_right ENat.one_ne_top]
      exact ih h
    · have hSet : Set.Ioo x y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ht =>
        h ((succ_le_of_lt ht.1).trans_lt ht.2)
      rw [hSet,Set.encard_empty]
      exact iff_of_false (fun hs => h ((step_mono_index x (show 1 ≤ k+1 by omega)).trans_lt hs))
        (by exact_mod_cast Nat.not_succ_le_zero k)

private theorem names_liftTuple {T : Type*} {n : ℕ}
    (t : Fin n → T) (i : Option (Fin n)) :
    names (liftTuple t) i = gapPoints t (i.elim 0 Fin.succ) := by
  cases i <;> rfl

private theorem GapMatch.to_lifted_match {n L : ℕ} {a : Fin n → I} {b : Fin n → J}
    (h : GapMatch L a b) (ha : StrictMono a) (hb : StrictMono b) :
    Match (L+1) (liftTuple a) (liftTuple b) := by
  intro i j k hk
  let ind : Option (Fin n) → Fin (n+1) := fun i => i.elim 0 Fin.succ
  simp only [names_liftTuple]
  cases k with
  | zero => exact (gapPoints_strict ha).le_iff_le.trans (gapPoints_strict hb).le_iff_le.symm
  | succ k =>
    rw [← lt_iff_next_le,← lt_iff_next_le]
    by_cases hij : ind i < ind j
    · rw [step_lt_iff_encard (gapPoints_strict ha hij),step_lt_iff_encard (gapPoints_strict hb hij)]
      have hk' : (k : ℕ∞) ≤ (L : ℕ∞) := by exact_mod_cast (Nat.le_of_succ_le_succ hk)
      have ht (c : ℕ∞) : (k : ℕ∞) ≤ min c (L : ℕ∞) ↔ (k : ℕ∞) ≤ c :=
        ⟨fun h => h.trans (min_le_left _ _),fun h => le_min h hk'⟩
      rw [← ht, h.between ha hb _ _ hij, ht]
    · have hn := le_of_not_gt hij
      exact iff_of_false (fun hl => hl.not_ge ((gapPoints_strict ha).monotone hn |>.trans (le_step _ _)))
        (fun hl => hl.not_ge ((gapPoints_strict hb).monotone hn |>.trans (le_step _ _)))

/-- Lemma `lem:ord` (a). At quantifier rank at most `d`, the manuscript's
cutoff `2^d - 1` suffices for increasing tuples. -/
theorem realizes_of_truncated_gaps (predI : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (predJ : ∀ y : J, ⊥ < y → ∃ z, succ z = y) {n d : ℕ} {a : Fin n → I} {b : Fin n → J}
    (ha : StrictMono a) (hb : StrictMono b) (hg : GapMatch (2^d - 1) a b)
    (φ : FormulaAt n) (hr : quantifierRank φ ≤ d) : realizes φ a ↔ realizes φ b := by
  have hp : 0 < (2 : ℕ)^d := by positivity
  have hm := hg.to_lifted_match ha hb
  rw [Nat.sub_add_cancel (show 1 ≤ 2^d from hp)] at hm
  exact realizes_of_lifted_match predI predJ φ a b (hm.mono (Nat.pow_le_pow_right (by decide) hr))


private def gapLower {n : ℕ} (lo : Option (Fin n)) (hi : Fin n) : FormulaAt n :=
  lo.elim ⊤ (fun i =>
    Language.Relations.boundedFormula₂ (L := L) CellGraph.Relation.parallel
      (.var (.inr i)) (.var (.inr hi)))

/-- There are at least `k` points strictly below the upper endpoint
and strictly above the lower endpoint, when one is supplied. The test
also asserts the order of the endpoints in the two-endpoint case. -/
def gapAtLeast : {n : ℕ} → ℕ → Option (Fin n) → Fin n → FormulaAt n
  | _, 0, lo, hi => gapLower lo hi
  | n, k+1, lo, hi =>
    (gapLower (lo.map Fin.castSucc) (Fin.last n) ⊓
      gapAtLeast k (some (Fin.last n)) hi.castSucc).ex

omit [OrderBot I] [NoMaxOrder I] [SuccOrder I] in
private theorem realizes_gapLower {n : ℕ} (a : Fin n → I) (lo : Option (Fin n)) (hi : Fin n) :
    realizes (gapLower lo hi) a ↔ names (liftTuple a) lo < liftTuple a hi := by
  letI := structureOfOrder I
  cases lo with
  | none =>
    change (⊤ : FormulaAt n).Realize default a ↔ (⊥ : WithBot I) < (a hi : WithBot I)
    exact iff_of_true (Language.BoundedFormula.realize_top.mpr trivial) (WithBot.bot_lt_coe _)
  | some i =>
    change a i < a hi ↔ (a i : WithBot I) < (a hi : WithBot I)
    exact WithBot.coe_lt_coe.symm

private theorem realizes_gapAtLeast_step {n : ℕ} (k : ℕ) (lo : Option (Fin n))
    (hi : Fin n) (a : Fin n → I) :
    realizes (gapAtLeast k lo hi) a ↔ step k (names (liftTuple a) lo) < liftTuple a hi := by
  induction k generalizing n with
  | zero => exact realizes_gapLower a lo hi
  | succ k ih =>
    letI := structureOfOrder I
    rw [gapAtLeast,OrderPowerTypes.realizes_ex]
    have he (x : I) : realizes (gapLower (lo.map Fin.castSucc) (Fin.last n) ⊓
        gapAtLeast k (some (Fin.last n)) hi.castSucc) (Fin.snoc a x) ↔
        names (liftTuple a) lo < (x : WithBot I) ∧ step k (x : WithBot I) < liftTuple a hi := by
      change Language.BoundedFormula.Realize (_ ⊓ _) default (Fin.snoc a x) ↔ _
      rw [Language.BoundedFormula.realize_inf]
      change (realizes (gapLower _ _) _ ∧ realizes (gapAtLeast _ _ _) _) ↔ _
      rw [realizes_gapLower,ih]
      cases lo <;> simp [names,liftTuple]
    simp only [he]
    constructor
    · rintro ⟨x,hx,hy⟩
      rw [show step (k+1) (names (liftTuple a) lo) = step k (succ (names (liftTuple a) lo))
        from add_step k 1 _]
      exact ((step_strict k).monotone (succ_le_of_lt hx)).trans_lt hy
    · intro h
      let z := names (liftTuple a) lo
      have hlt : z < succ z := lt_succ z
      obtain ⟨x,hx⟩ := WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt hlt).ne'
      exact ⟨x,hx.symm ▸ hlt,by
        rw [hx]
        exact (add_step k 1 z) ▸ h⟩

private def gapIndex {n : ℕ} (i : Fin (n+1)) : Option (Fin n) :=
  Fin.cases none some i

private theorem names_gapIndex {T : Type*} {n : ℕ} (a : Fin n → T) (i : Fin (n+1)) :
    names (liftTuple a) (gapIndex i) = gapPoints a i := by
  exact Fin.cases rfl (fun _ => rfl) i

private theorem min_eq_of_thresholds {a b : ℕ∞} {L : ℕ}
    (h : ∀ k : ℕ, k ≤ L → ((k : ℕ∞) ≤ a ↔ (k : ℕ∞) ≤ b)) :
    min a (L : ℕ∞) = min b (L : ℕ∞) := by
  have hfin (c : ℕ∞) : min c (L : ℕ∞) ≠ ⊤ :=
    ((min_le_right _ _).trans_lt (ENat.coe_lt_top L)).ne
  have direction (x y : ℕ∞) (hxy : ∀ k : ℕ, k ≤ L → (k : ℕ∞) ≤ x → (k : ℕ∞) ≤ y) :
      min x (L : ℕ∞) ≤ min y (L : ℕ∞) := by
    let k := (min x (L : ℕ∞)).toNat
    have hk : (k : ℕ∞) = min x (L : ℕ∞) := ENat.coe_toNat (hfin x)
    have hkL : k ≤ L := by exact_mod_cast hk ▸ min_le_right x (L : ℕ∞)
    exact le_min ((hk ▸ hxy k hkL (hk.symm ▸ min_le_left _ _))) (min_le_right _ _)
  exact le_antisymm (direction a b (fun k hk => (h k hk).mp))
    (direction b a (fun k hk => (h k hk).mpr))

omit [OrderBot I] [NoMaxOrder I] [SuccOrder I] [OrderBot J] [NoMaxOrder J] [SuccOrder J] in
private theorem gapMatch_zero {n : ℕ} (a : Fin n → I) (b : Fin n → J) : GapMatch 0 a b :=
  fun _ => by simp

private theorem realizes_gapAtLeast_iff_encard {T : Type*} [LinearOrder T] [OrderBot T]
    [NoMaxOrder T] [SuccOrder T] {n : ℕ} (c : Fin n → T) (hc : StrictMono c)
    (i : Fin n) (k : ℕ) :
    realizes (gapAtLeast k (gapIndex i.castSucc) i) c ↔
      (k : ℕ∞) ≤ (Set.Ioo (gapPoints c i.castSucc) (gapPoints c i.succ)).encard := by
  rw [realizes_gapAtLeast_step, names_gapIndex]
  have h : i.castSucc < i.succ := (show i.val < i.val + 1 from Nat.lt_succ_self _)
  exact step_lt_iff_encard (gapPoints_strict hc h) k

/-- Lemma `lem:ord` (b). Matching all positive gap truncations is
equivalent to having the same complete pure order type. -/
theorem sameType_iff_truncated_gaps (predI : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (predJ : ∀ y : J, ⊥ < y → ∃ z, succ z = y) {n : ℕ} {a : Fin n → I} {b : Fin n → J}
    (ha : StrictMono a) (hb : StrictMono b) :
    OrderPowerTypes.SameType a b ↔ ∀ L : ℕ, 0 < L → GapMatch L a b := by
  constructor
  · intro hs L _ i
    apply min_eq_of_thresholds
    intro k _
    exact (realizes_gapAtLeast_iff_encard a ha i k).symm.trans
      ((hs _).trans (realizes_gapAtLeast_iff_encard b hb i k))
  · intro h φ
    let d := quantifierRank φ
    have hg : GapMatch (2^d-1) a b := by
      by_cases hz : 2^d-1 = 0
      · rw [hz]; exact gapMatch_zero a b
      · exact h _ (Nat.pos_of_ne_zero hz)
    exact realizes_of_truncated_gaps predI predJ ha hb hg φ le_rfl

private theorem strictMono_singleton {T : Type*} [Preorder T] (x : T) :
    StrictMono (fun _ : Fin 1 => x) :=
  fun i j h => (h.ne (Subsingleton.elim i j)).elim

/-- Lemma `lem:ord` (c), first assertion. The least points have the same
complete pure order type. -/
theorem least_sameType (predI : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (predJ : ∀ y : J, ⊥ < y → ∃ z, succ z = y) :
    OrderPowerTypes.SameType (fun _ : Fin 1 => (⊥ : I)) (fun _ : Fin 1 => (⊥ : J)) := by
  apply (sameType_iff_truncated_gaps predI predJ
    (strictMono_singleton _) (strictMono_singleton _)).mpr
  intro L _
  apply (gapMatch_iff_intervals _ _).mpr
  exact ⟨by simp, Fin.elim0⟩

/-- Lemma `lem:ord` (c), sentence equivalence, in the pure strict-order language. -/
theorem discrete_orders_elementarily_equivalent (predI : ∀ y : I, ⊥ < y → ∃ z, succ z = y)
    (predJ : ∀ y : J, ⊥ < y → ∃ z, succ z = y) (φ : L.Sentence) :
    letI := structureOfOrder I
    letI := structureOfOrder J
    I ⊨ φ ↔ J ⊨ φ := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  have h := (least_sameType predI predJ).reindex (Fin.elim0 : Fin 0 → Fin 1)
  have he : realizes φ (Fin.elim0 : Fin 0 → I) ↔ realizes φ (Fin.elim0 : Fin 0 → J) := by
    have hl : (fun _ : Fin 1 => (⊥ : I)) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hr : (fun _ : Fin 1 => (⊥ : J)) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 :=
      Subsingleton.elim _ _
    simpa only [hl,hr] using h φ
  exact (OrderPowerTypes.realizes_sentence (T := I) φ).symm.trans
    (he.trans (OrderPowerTypes.realizes_sentence (T := J) φ))

end Exact

end YTheoryNIP.DiscreteOrderTheory
