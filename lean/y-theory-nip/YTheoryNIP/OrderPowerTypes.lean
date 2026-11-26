import YTheoryNIP.OrderPowerRelabel
import YTheoryNIP.OrderPresentation
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Data.Nat.Find

/-! Finite tuples in the countably saturated index orders used by the coordinate comparison. -/

namespace YTheoryNIP.OrderPowerTypes

open FirstOrder Filter OmittedColumnPower OrderPresentation
open scoped FirstOrder

noncomputable section

universe u

private abbrev L := OrderRelativization.orderLanguage

variable (U : Ultrafilter ℕ)

private theorem selectFamily {T : Type u} [Nonempty T] (hU : (U : Filter ℕ) ≤ atTop)
    (P : ℕ → ℕ → T → Prop)
    (h : ∀ n, ∀ᶠ w in U, ∃ x, ∀ k < n, P k w x) :
    ∃ x : ℕ → T, ∀ k, ∀ᶠ w in U, P k w (x w) := by
  classical
  let Q (w n : ℕ) := ∃ x, ∀ k < n, P k w x
  let m (w : ℕ) := Nat.findGreatest (Q w) w
  have hm (w : ℕ) : Q w (m w) := Nat.findGreatest_spec (Nat.zero_le _) ⟨Classical.choice inferInstance, by simp⟩
  refine ⟨fun w => Classical.choose (hm w), fun k => ?_⟩
  filter_upwards [h (k+1), (show ∀ᶠ w in U, k+1 ≤ w from hU (eventually_ge_atTop _))] with w hw hw'
  exact Classical.choose_spec (hm w) k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
    (Nat.le_findGreatest hw' hw))

variable {S : Type u} [LinearOrder S]

@[implicit_reducible] private def orderPowerStructure [Nonempty S] :
    L.Structure ((U : Filter ℕ).Product (fun _ => S)) :=
  letI := structureOfOrder S
  inferInstance

/-- The `<` structure on germs is the classical order ultrapower. -/
def germIso [Nonempty S] :
    @Language.Equiv L (GermOf U S) ((U : Filter ℕ).Product (fun _ => S))
      (structureOfOrder _) (orderPowerStructure U) := by
  letI := structureOfOrder S
  letI := structureOfOrder (GermOf U S)
  refine { toEquiv := Quotient.congr (Equiv.refl _) (fun _ _ => Iff.rfl)
           map_fun' := fun f => nomatch f
           map_rel' := ?_ }
  intro n r a
  cases r
  have h (i : Fin 2) : ∃ f : ℕ → S, (f : GermOf U S) = a i :=
    Germ.inductionOn (a i) fun f => ⟨f,rfl⟩
  obtain ⟨i, hi⟩ := h 0
  obtain ⟨j, hj⟩ := h 1
  have ha : a = ![(i : GermOf U S), (j : GermOf U S)] := by
    funext k
    fin_cases k
    · exact hi.symm
    · exact hj.symm
  rw [ha]
  exact (germ_lt_iff U i j).symm

abbrev FormulaAt (n : ℕ) := L.BoundedFormula Empty n

def realizes {T : Type*} [LT T] {n : ℕ} (φ : FormulaAt n) (a : Fin n → T) : Prop :=
  letI := structureOfOrder T
  φ.Realize default a

theorem realizes_germ [Nonempty S] {n : ℕ} (φ : FormulaAt n) (a : Fin n → ℕ → S) :
    realizes φ (fun i => (a i : GermOf U S)) ↔ ∀ᶠ w in U, realizes φ (fun i => a i w) := by
  letI := structureOfOrder S
  letI := structureOfOrder (GermOf U S)
  let v : Empty → (ℕ → S) := Empty.elim
  have h := (germIso (S := S) U).toElementaryEmbedding.map_boundedFormula
    φ (fun i => (v i : GermOf U S)) (fun i => (a i : GermOf U S))
  have h' := Language.Ultraproduct.boundedFormula_realize_cast (u := U) φ v a
  have hv (w : ℕ) : (fun i => v i w) = (default : Empty → S) := Subsingleton.elim _ _
  have h₁ : (fun i => (v i : GermOf U S)) = (default : Empty → GermOf U S) := Subsingleton.elim _ _
  rw [h₁] at h
  have h₂ : (fun i => (v i : (U : Filter ℕ).Product (fun _ => S))) =
      (germIso U (S := S) ∘ (default : Empty → GermOf U S)) := Subsingleton.elim _ _
  rw [h₂] at h'
  simp only [hv] at h'
  exact h.symm.trans h'

theorem realizes_ex {T : Type*} [LT T] {n : ℕ} (φ : FormulaAt (n+1)) (a : Fin n → T) :
    realizes φ.ex a ↔ ∃ b, realizes φ (Fin.snoc a b) := by
  letI := structureOfOrder T
  exact Language.BoundedFormula.realize_ex

private def formulaPrefix {n : ℕ} (φ : ℕ → FormulaAt n) : ℕ → FormulaAt n
  | 0 => ⊤
  | k+1 => formulaPrefix φ k ⊓ φ k

private theorem realizes_prefix {T : Type u} [LT T] {n : ℕ} (φ : ℕ → FormulaAt n)
    (k : ℕ) (a : Fin n → T) :
    realizes (formulaPrefix φ k) a ↔ ∀ j < k, realizes (φ j) a := by
  letI := structureOfOrder T
  induction k with
  | zero => simp [formulaPrefix, realizes, Language.BoundedFormula.realize_top]
  | succ k ih =>
    change (Language.BoundedFormula.Realize (formulaPrefix φ k ⊓ φ k) default a) ↔ _
    rw [Language.BoundedFormula.realize_inf]
    change (realizes (formulaPrefix φ k) a ∧ realizes (φ k) a) ↔ _
    refine (and_congr ih Iff.rfl).trans ⟨?_,?_⟩
    · intro h j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact h.1 _ hlt
      · exact h.2
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self _)⟩

/-- A finitely satisfiable sequence of one-variable formulas over a finite tuple is realized. -/
theorem realizes_sequence [Nonempty S] (hU : (U : Filter ℕ) ≤ atTop)
    {n : ℕ} (a : Fin n → GermOf U S) (φ : ℕ → FormulaAt (n+1))
    (h : ∀ k, ∃ b, ∀ j < k, realizes (φ j) (Fin.snoc a b)) :
    ∃ b, ∀ j, realizes (φ j) (Fin.snoc a b) := by
  classical
  have hreps (i : Fin n) : ∃ f : ℕ → S, (f : GermOf U S) = a i :=
    Germ.inductionOn (a i) fun f => ⟨f,rfl⟩
  choose rep hrep using hreps
  have ha : a = fun i => (rep i : GermOf U S) := (funext hrep).symm
  subst a
  let P (j w : ℕ) (b : S) := realizes (φ j) (Fin.snoc (fun i => rep i w) b)
  have he (k : ℕ) : ∀ᶠ w in U, ∃ b, ∀ j < k, P j w b := by
    have hex := (realizes_ex _ _).mpr ((h k).imp fun b hb => (realizes_prefix φ k _).mpr hb)
    filter_upwards [(realizes_germ U (formulaPrefix φ k).ex rep).mp hex] with w hw
    exact ((realizes_ex _ _).mp hw).imp fun b hb => (realizes_prefix φ k _).mp hb
  obtain ⟨b, hb⟩ := selectFamily U hU P he
  refine ⟨(b : GermOf U S), fun j => ?_⟩
  have hsnoc : (fun i => ((Fin.snoc rep b : Fin (n+1) → ℕ → S) i : GermOf U S)) =
      Fin.snoc (fun i => (rep i : GermOf U S)) (b : GermOf U S) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [← hsnoc, realizes_germ]
  refine (hb j).mono fun w hw => ?_
  have heq : (fun i => (Fin.snoc rep b : Fin (n+1) → ℕ → S) i w) = Fin.snoc (fun i => rep i w) (b w) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [heq]
  exact hw

def SameType {A B : Type*} [LT A] [LT B] {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop :=
  ∀ φ : FormulaAt n, realizes φ a ↔ realizes φ b

theorem realizes_not {T : Type*} [LT T] {n : ℕ} (φ : FormulaAt n) (a : Fin n → T) :
    realizes φ.not a ↔ ¬ realizes φ a := by
  letI := structureOfOrder T
  exact Language.BoundedFormula.realize_not

private instance : Countable L.Symbols := by
  change Countable ((Σ n, CellGraph.language.Functions n) ⊕
    (Σ n, CellGraph.language.Relations n))
  letI : IsEmpty (Σ n, CellGraph.language.Functions n) := ⟨fun ⟨_,x⟩ => Empty.elim x⟩
  letI : Subsingleton (Σ n, CellGraph.language.Relations n) := ⟨by
    rintro ⟨_,a⟩ ⟨_,b⟩
    cases a
    cases b
    rfl⟩
  infer_instance

private instance {n : ℕ} : Countable (FormulaAt n) :=
  Function.Injective.countable (f := fun φ => (⟨n,φ⟩ : Σ n, FormulaAt n)) sigma_mk_injective

/-- The type of a matched finite tuple extends to include any additional point. -/
theorem SameType.extend {A B : Type*} [LinearOrder A] [LinearOrder B] [Nonempty B]
    (hU : (U : Filter ℕ) ≤ atTop) {n : ℕ} {a : Fin n → GermOf U A}
    {b : Fin n → GermOf U B} (h : SameType a b) (z : GermOf U A) :
    ∃ w : GermOf U B, SameType (Fin.snoc a z) (Fin.snoc b w) := by
  classical
  letI : Nonempty (FormulaAt (n+1)) := ⟨⊥⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (FormulaAt (n+1))
  let φ (k : ℕ) := if realizes (e k) (Fin.snoc a z) then e k else (e k).not
  have hr (k : ℕ) : realizes (φ k) (Fin.snoc a z) := by
    by_cases hk : realizes (e k) (Fin.snoc a z)
    · simpa only [φ, if_pos hk] using hk
    · simpa only [φ, if_neg hk, realizes_not] using hk
  have hf (k : ℕ) : ∃ w, ∀ j < k, realizes (φ j) (Fin.snoc b w) := by
    have ha := (realizes_ex _ _).mpr ⟨z, (realizes_prefix φ k _).mpr (fun j _ => hr j)⟩
    obtain ⟨w, hw⟩ := (realizes_ex _ _).mp ((h (formulaPrefix φ k).ex).mp ha)
    exact ⟨w,(realizes_prefix φ k _).mp hw⟩
  obtain ⟨w,hw⟩ := realizes_sequence U hU b φ hf
  refine ⟨w, fun ψ => ?_⟩
  obtain ⟨k,rfl⟩ := he ψ
  by_cases hk : realizes (e k) (Fin.snoc a z)
  · exact iff_of_true hk (by simpa only [φ, if_pos hk] using hw k)
  · exact iff_of_false hk (by simpa only [φ, if_neg hk, realizes_not] using hw k)

theorem SameType.eq_iff {A B : Type*} [LT A] [LT B] {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (h : SameType a b) (i j : Fin n) : a i = a j ↔ b i = b j :=
  h (.equal (.var (.inr i)) (.var (.inr j)))

theorem SameType.lt_iff {A B : Type*} [LT A] [LT B] {n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (h : SameType a b) (i j : Fin n) : a i < a j ↔ b i < b j := by
  let φ : FormulaAt n := Language.Relations.boundedFormula₂ (L := L) CellGraph.Relation.parallel
    (.var (.inr i)) (.var (.inr j))
  exact h φ

theorem realizes_sentence {T : Type*} [LT T] (φ : L.Sentence) :
    letI := structureOfOrder T
    realizes φ (Fin.elim0 : Fin 0 → T) ↔ T ⊨ φ := by
  letI := structureOfOrder T
  exact Language.Formula.boundedFormula_realize_eq_realize φ default Fin.elim0

private def ltAt {n : ℕ} (i j : Fin n) : FormulaAt n :=
  Language.Relations.boundedFormula₂ (L := L) CellGraph.Relation.parallel
    (.var (.inr i)) (.var (.inr j))

private theorem realizes_ltAt {T : Type u} [LT T] {n : ℕ} (a : Fin n → T) (i j : Fin n) :
    realizes (ltAt i j) a ↔ a i < a j := by
  letI := structureOfOrder T
  change (ltAt i j).Realize default a ↔ _
  rw [ltAt, Language.BoundedFormula.realize_rel₂]
  rfl

private theorem realizes_all {T : Type u} [LT T] {n : ℕ} (a : Fin n → T)
    (φ : FormulaAt (n+1)) : realizes φ.all a ↔ ∀ t, realizes φ (Fin.snoc a t) := by
  letI := structureOfOrder T
  exact Language.BoundedFormula.realize_all

private theorem realizes_inf {T : Type u} [LT T] {n : ℕ} (a : Fin n → T)
    (φ ψ : FormulaAt n) : realizes (φ ⊓ ψ) a ↔ realizes φ a ∧ realizes ψ a := by
  letI := structureOfOrder T
  exact Language.BoundedFormula.realize_inf

private def botFormula {n : ℕ} (i : Fin n) : FormulaAt n :=
  (ltAt (Fin.last n) i.castSucc).not.all

private theorem realizes_botFormula {T : Type*} [LinearOrder T] [OrderBot T]
    {n : ℕ} (c : Fin n → T) (i : Fin n) : realizes (botFormula i) c ↔ c i = ⊥ := by
  simp only [botFormula, realizes_all, realizes_not, realizes_ltAt, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h => le_antisymm (le_of_not_gt (h ⊥)) bot_le, fun h t => h ▸ not_lt_bot⟩

theorem SameType.bot_iff {A B : Type*} [LinearOrder A] [LinearOrder B] [OrderBot A] [OrderBot B]
    {n : ℕ} {a : Fin n → A} {b : Fin n → B} (h : SameType a b) (i : Fin n) :
    a i = ⊥ ↔ b i = ⊥ :=
  (realizes_botFormula a i).symm.trans ((h (botFormula i)).trans (realizes_botFormula b i))

private def coverFormula {n : ℕ} (i j : Fin n) : FormulaAt n :=
  ltAt i j ⊓ ((ltAt i.castSucc (Fin.last n) ⊓ ltAt (Fin.last n) j.castSucc).not).all

private theorem realizes_coverFormula {T : Type*} [LinearOrder T] {n : ℕ}
    (c : Fin n → T) (i j : Fin n) : realizes (coverFormula i j) c ↔ c i ⋖ c j := by
  simp only [coverFormula, realizes_inf, realizes_all, realizes_not, realizes_ltAt,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h => ⟨h.1, fun _ h₁ h₂ => h.2 _ ⟨h₁, h₂⟩⟩,
    fun h => ⟨h.lt, fun _ h' => h.2 h'.1 h'.2⟩⟩

theorem SameType.covBy_iff {A B : Type*} [LinearOrder A] [LinearOrder B]
    {n : ℕ} {a : Fin n → A} {b : Fin n → B} (h : SameType a b) (i j : Fin n) :
    a i ⋖ a j ↔ b i ⋖ b j :=
  (realizes_coverFormula a i j).symm.trans ((h (coverFormula i j)).trans (realizes_coverFormula b i j))

theorem modelsNat_germ [Nonempty S] (h : ModelsNat S) : ModelsNat (GermOf U S) := by
  letI := structureOfOrder (GermOf U S)
  change GermOf U S ⊨ L.completeTheory ℕ
  apply (Language.Theory.model_iff _).mpr
  intro φ hφ
  apply (realizes_sentence (T := GermOf U S) φ).mp
  have he := realizes_germ U φ (Fin.elim0 : Fin 0 → ℕ → S)
  have hp : ∀ᶠ w in U, realizes φ (fun i => (Fin.elim0 : Fin 0 → ℕ → S) i w) :=
    .of_forall fun w => by
      letI := structureOfOrder S
      have hf : (fun i : Fin 0 => (Fin.elim0 : Fin 0 → ℕ → S) i w) = (Fin.elim0 : Fin 0 → S) :=
        Subsingleton.elim _ _
      rw [hf]
      exact (realizes_sentence (T := S) φ).mpr (h.realize_of_mem φ hφ)
  have hf : (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → ℕ → S) i : GermOf U S)) =
      (Fin.elim0 : Fin 0 → GermOf U S) := Subsingleton.elim _ _
  rw [hf] at he
  exact he.mpr hp

theorem SameType.empty {A B : Type*} [LT A] [LT B]
    (hA : ModelsNat A) (hB : ModelsNat B) :
    SameType (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  intro φ
  letI := structureOfOrder A
  letI := structureOfOrder B
  letI : L.Structure ℕ := OrderRelativization.natOrderStructure
  change A ⊨ L.completeTheory ℕ at hA
  change B ⊨ L.completeTheory ℕ at hB
  letI := hA
  letI := hB
  exact (realizes_sentence (T := A) φ).trans
    ((Language.realize_iff_of_model_completeTheory ℕ A φ).trans
      ((Language.realize_iff_of_model_completeTheory ℕ B φ).symm.trans
        (realizes_sentence (T := B) φ).symm))

theorem SameType.symm {A B : Type*} [LT A] [LT B] {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} (h : SameType a b) : SameType b a :=
  fun φ => (h φ).symm

private theorem realizes_reindex {T : Type*} [LT T] {n m : ℕ}
    (φ : FormulaAt m) (g : Fin m → Fin n) (x : Fin n → T) :
    realizes (Language.BoundedFormula.relabel Sum.inr
        ((φ.toFormula.relabel (Sum.elim Empty.elim id)).relabel g)) x ↔
      realizes φ (x ∘ g) := by
  letI := structureOfOrder T
  unfold realizes
  rw [Language.Formula.realize_relabel_sumInr, Language.Formula.realize_relabel,
    Language.Formula.realize_relabel, Language.BoundedFormula.realize_toFormula]
  rw [Subsingleton.elim (((x ∘ g) ∘ Sum.elim Empty.elim id) ∘ Sum.inl) default]
  rfl

/-- Reindexing a finite tuple, with repetition allowed, preserves its order type. -/
theorem SameType.reindex {A B : Type*} [LT A] [LT B] {n m : ℕ}
    {a : Fin n → A} {b : Fin n → B} (h : SameType a b) (g : Fin m → Fin n) :
    SameType (a ∘ g) (b ∘ g) := by
  intro φ
  let ψ : L.Formula (Fin m) := φ.toFormula.relabel (Sum.elim Empty.elim id)
  let θ : FormulaAt n := Language.BoundedFormula.relabel Sum.inr (ψ.relabel g)
  exact (realizes_reindex φ g a).symm.trans ((h θ).trans (realizes_reindex φ g b))

/-- Countable saturation for one-variable constraints with a possibly
different finite tuple of parameters in each constraint. -/
theorem realizes_sequence_varying [Nonempty S] (hU : (U : Filter ℕ) ≤ atTop)
    (arity : ℕ → ℕ) (a : (k : ℕ) → Fin (arity k) → GermOf U S)
    (φ : (k : ℕ) → FormulaAt (arity k + 1))
    (h : ∀ n, ∃ b, ∀ j < n, realizes (φ j) (Fin.snoc (a j) b)) :
    ∃ b, ∀ j, realizes (φ j) (Fin.snoc (a j) b) := by
  have rep_exists (j : ℕ) (i : Fin (arity j)) :
      ∃ f : ℕ → S, (f : GermOf U S) = a j i :=
    Germ.inductionOn (a j i) fun f => ⟨f,rfl⟩
  choose rep hrep using rep_exists
  let P (j w : ℕ) (b : S) := realizes (φ j) (Fin.snoc (fun i => rep j i w) b)
  have iff_rep (j : ℕ) (b : ℕ → S) :
      realizes (φ j) (Fin.snoc (a j) (b : GermOf U S)) ↔ ∀ᶠ w in U, P j w (b w) := by
    have hg : (fun i => ((Fin.snoc (rep j) b : Fin (arity j + 1) → ℕ → S) i : GermOf U S)) =
        Fin.snoc (a j) (b : GermOf U S) := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp
      · simpa only [Fin.snoc_castSucc] using hrep j k
    rw [← hg, realizes_germ]
    apply Filter.eventually_congr
    exact .of_forall fun w => by
      have ha : (fun i => (Fin.snoc (rep j) b : Fin (arity j + 1) → ℕ → S) i w) =
          Fin.snoc (fun i => rep j i w) (b w) := by
        funext i
        refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
      rw [ha]
  obtain ⟨b,hb⟩ := selectFamily U hU P fun n => by
    obtain ⟨b,hb⟩ := h n
    obtain ⟨f,rfl⟩ : ∃ f : ℕ → S, (f : GermOf U S) = b := Germ.inductionOn b fun f => ⟨f,rfl⟩
    have he : ∀ j : Fin n, ∀ᶠ w in U, P j w (f w) :=
      fun j => (iff_rep j f).mp (hb j j.isLt)
    exact (Filter.eventually_all.mpr he).mono fun w hw => ⟨f w, fun j hj => hw ⟨j,hj⟩⟩
  exact ⟨(b : GermOf U S), fun j => (iff_rep j b).mpr (hb j)⟩

/-- Each finite selection of pairs carries the same pure order type.
The relation is permitted to be empty, and repeated coordinates are allowed. -/
def Matches {A B : Type u} [LT A] [LT B] (R : Set (A × B)) : Prop :=
  ∀ n (a : Fin n → A × B), (∀ i, a i ∈ R) →
    SameType (Prod.fst ∘ a) (Prod.snd ∘ a)

theorem Matches.mono {A B : Type u} [LT A] [LT B] {R T : Set (A × B)}
    (h : Matches T) (hRT : R ⊆ T) : Matches R :=
  fun n a ha => h n a fun i => hRT (ha i)

theorem Matches.singleValued {A B : Type u} [LT A] [LT B] {R : Set (A × B)}
    (h : Matches R) {a : A} {b c : B} (hb : (a,b) ∈ R) (hc : (a,c) ∈ R) : b = c := by
  have ht := h 2 ![(a,b),(a,c)] (by intro i; fin_cases i <;> assumption)
  exact (ht.eq_iff 0 1).mp rfl

theorem Matches.swap {A B : Type u} [LT A] [LT B] {R : Set (A × B)} (h : Matches R) :
    Matches (Prod.swap ⁻¹' R : Set (B × A)) :=
  fun n a ha => (h n (Prod.swap ∘ a) ha).symm

theorem Matches.diagonal {A : Type u} [LinearOrder A] [Nonempty A]
    {R : Set (A × A)} (h : Matches R) :
    Matches ((fun p : A × A => ((Germ.ofFun (fun _ : ℕ => p.1) : GermOf U A),
      (Germ.ofFun (fun _ : ℕ => p.2) : GermOf U A))) '' R) := by
  intro n a ha φ
  choose b hb hab using ha
  have hl : Prod.fst ∘ a = fun i => ((fun _ : ℕ => (b i).1) : GermOf U A) :=
    funext fun i => congrArg Prod.fst (hab i).symm
  have hr : Prod.snd ∘ a = fun i => ((fun _ : ℕ => (b i).2) : GermOf U A) :=
    funext fun i => congrArg Prod.snd (hab i).symm
  rw [hl,hr,realizes_germ,realizes_germ,Filter.eventually_const,Filter.eventually_const]
  exact h n b hb φ

private theorem SameType.snoc_reindex {A B : Type u} [LT A] [LT B] {n m : ℕ}
    {a : Fin n → A} {b : Fin n → B} {x : A} {y : B}
    (h : SameType (Fin.snoc a x) (Fin.snoc b y)) (g : Fin m → Fin n) :
    SameType (Fin.snoc (a ∘ g) x) (Fin.snoc (b ∘ g) y) := by
  have comp {T : Type u} (c : Fin n → T) (z : T) :
      Fin.snoc c z ∘ Fin.snoc (Fin.castSucc ∘ g) (Fin.last n) =
        Fin.snoc (c ∘ g) z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simpa only [comp] using h.reindex (Fin.snoc (Fin.castSucc ∘ g) (Fin.last n))

private theorem matches_insert {A B : Type u} [LT A] [LT B] {R : Set (A × B)} {x : A} {y : B}
    (h : ∀ n (a : Fin n → R),
      SameType (Fin.snoc (fun i => (a i).val.1) x) (Fin.snoc (fun i => (a i).val.2) y)) :
    Matches (insert (x,y) R) := by
  classical
  intro n a ha
  let s := (Finset.univ.image a).filter (· ∈ R)
  let e := Fintype.equivFin ↥s
  let b : Fin (Fintype.card ↥s) → R := fun i =>
    ⟨(e.symm i).val, (Finset.mem_filter.mp (e.symm i).property).2⟩
  let g (i : Fin n) : Fin (Fintype.card ↥s + 1) :=
    if hi : a i ∈ R then (e ⟨a i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩⟩).castSucc
    else Fin.last _
  have hcomp : Fin.snoc (fun i => (b i).val) (x,y) ∘ g = a := by
    funext i
    by_cases hi : a i ∈ R
    · simp [g,hi,b]
    · have hh : a i = (x,y) := (Set.mem_insert_iff.mp (ha i)).resolve_right hi
      simpa only [Function.comp_apply, g, dif_neg hi, Fin.snoc_last] using hh.symm
  have get {T : Type u} (f : A × B → T) :
      Fin.snoc (fun i => f (b i).val) (f (x,y)) ∘ g = f ∘ a := by
    have hh : Fin.snoc (fun i => f (b i).val) (f (x,y)) =
        f ∘ Fin.snoc (fun i => (b i).val) (x,y) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [hh, Function.comp_assoc, hcomp]
  simpa only [get] using (h _ b).reindex g

/-- A countable partial elementary order map into a nonprincipal
ultrapower over ℕ extends to include any one source point. -/
theorem Matches.extend_one {A B : Type u} [LinearOrder A] [LinearOrder B] [Nonempty B]
    (hU : (U : Filter ℕ) ≤ atTop) {R : Set (GermOf U A × GermOf U B)}
    (hR : R.Countable) (h : Matches R) (x : GermOf U A) :
    ∃ y : GermOf U B, Matches (insert (x,y) R) := by
  classical
  letI : Countable ↥R := hR.to_subtype
  let C := Σ n : ℕ, (Fin n → ↥R) × FormulaAt (n+1)
  letI : Nonempty C := ⟨⟨0,Fin.elim0,⊥⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat C
  let arity (k : ℕ) := (e k).1
  let left (k : ℕ) (i : Fin (arity k)) := ((e k).2.1 i).val.1
  let right (k : ℕ) (i : Fin (arity k)) := ((e k).2.1 i).val.2
  let ψ (k : ℕ) : FormulaAt (arity k+1) := (e k).2.2
  let φ (k : ℕ) := if realizes (ψ k) (Fin.snoc (left k) x) then ψ k else (ψ k).not
  have hφ (k : ℕ) : realizes (φ k) (Fin.snoc (left k) x) := by
    by_cases hk : realizes (ψ k) (Fin.snoc (left k) x)
    · simpa only [φ, if_pos hk] using hk
    · simpa only [φ, if_neg hk, realizes_not] using hk
  have hf (k : ℕ) : ∃ y, ∀ j < k, realizes (φ j) (Fin.snoc (right j) y) := by
    let Q := Σ j : Fin k, Fin (arity j)
    let g := Fintype.equivFin Q
    let p (i : Fin (Fintype.card Q)) : R := (e (g.symm i).1).2.1 (g.symm i).2
    obtain ⟨y,hy⟩ := (h _ (fun i => (p i).val) (fun i => (p i).property)).extend U hU x
    refine ⟨y,fun j hj => ?_⟩
    let f (i : Fin (arity j)) : Fin (Fintype.card Q) := g ⟨⟨j,hj⟩,i⟩
    have hl : (Prod.fst ∘ (fun i => (p i).val)) ∘ f = left j := by
      funext i
      change (p (g ⟨⟨j,hj⟩,i⟩)).val.1 = left j i
      unfold p
      rw [g.symm_apply_apply]
    have hr : (Prod.snd ∘ (fun i => (p i).val)) ∘ f = right j := by
      funext i
      change (p (g ⟨⟨j,hj⟩,i⟩)).val.2 = right j i
      unfold p
      rw [g.symm_apply_apply]
    have hs := hy.snoc_reindex f
    rw [hl,hr] at hs
    exact (hs (φ j)).mp (hφ j)
  obtain ⟨y,hy⟩ := realizes_sequence_varying U hU arity right φ hf
  refine ⟨y,matches_insert fun n a χ => ?_⟩
  obtain ⟨j,hj⟩ := he ⟨n,a,χ⟩
  have hj' : realizes (ψ j) (Fin.snoc (left j) x) ↔ realizes (ψ j) (Fin.snoc (right j) y) := by
    by_cases ht : realizes (ψ j) (Fin.snoc (left j) x)
    · exact iff_of_true ht (by simpa only [φ,if_pos ht] using hy j)
    · exact iff_of_false ht (by simpa only [φ,if_neg ht,realizes_not] using hy j)
  change realizes ((e j).2.2) (Fin.snoc (fun i => ((e j).2.1 i).val.1) x) ↔
    realizes ((e j).2.2) (Fin.snoc (fun i => ((e j).2.1 i).val.2) y) at hj'
  rw [hj] at hj'
  exact hj'

/-- Extend the domain of a countable partial elementary order map by a
countable set. The range can be extended by applying this to the inverse. -/
theorem Matches.extend_countable {A B : Type u} [LinearOrder A] [LinearOrder B] [Nonempty B]
    (hU : (U : Filter ℕ) ≤ atTop) {R : Set (GermOf U A × GermOf U B)}
    (hR : R.Countable) (h : Matches R) (s : Set (GermOf U A)) (hs : s.Countable) :
    ∃ T : Set (GermOf U A × GermOf U B),
      T.Countable ∧ Matches T ∧ R ⊆ T ∧ s ⊆ Prod.fst '' T := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨R,hR,h,Set.Subset.rfl,Set.empty_subset _⟩
  letI : Nonempty ↥s := hne.to_subtype
  letI : Countable ↥s := hs.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat ↥s
  let P := {T : Set (GermOf U A × GermOf U B) // T.Countable ∧ Matches T}
  have ext (p : P) (n : ℕ) :
      ∃ q : P, p.val ⊆ q.val ∧ (e n).val ∈ Prod.fst '' q.val := by
    obtain ⟨y,hy⟩ := p.property.2.extend_one U hU p.property.1 (e n).val
    exact ⟨⟨insert ((e n).val,y) p.val,p.property.1.insert _,hy⟩,
      Set.subset_insert _ _,⟨((e n).val,y),Set.mem_insert _ _,rfl⟩⟩
  let p : ℕ → P := Nat.rec ⟨R,hR,h⟩ (fun n p => Classical.choose (ext p n))
  have hp (n : ℕ) : (p n).val ⊆ (p (n+1)).val ∧ (e n).val ∈ Prod.fst '' (p (n+1)).val :=
    Classical.choose_spec (ext (p n) n)
  have hm : Monotone (fun n => (p n).val) := monotone_nat_of_le_succ fun n => (hp n).1
  let T := ⋃ n, (p n).val
  refine ⟨T,Set.countable_iUnion (fun n => (p n).property.1),?_,?_,?_⟩
  · intro n a ha
    choose m hm' using fun i => Set.mem_iUnion.mp (ha i)
    let k := Finset.univ.sup m
    exact (p k).property.2 n a fun i => hm (Finset.le_sup (Finset.mem_univ i)) (hm' i)
  · exact Set.subset_iUnion (fun n => (p n).val) 0
  · intro z hz
    obtain ⟨n,hn⟩ := he ⟨z,hz⟩
    obtain ⟨b,hb,heb⟩ := (hp n).2
    exact ⟨b,Set.mem_iUnion.mpr ⟨n+1,hb⟩,heb.trans (congrArg Subtype.val hn)⟩

/-- The index power of an infinite order by a nonprincipal ultrafilter on
ℕ is uncountable. A countable list omits a point by countable saturation. -/
theorem germ_uncountable [Infinite S] [Nonempty S] (hU : (U : Filter ℕ) ≤ atTop) :
    ¬ Countable (GermOf U S) := by
  have hinj : Function.Injective (fun x : S => (Germ.ofFun (fun _ : ℕ => x) : GermOf U S)) := by
    intro x y h
    exact Filter.eventually_const.mp (Germ.coe_eq.mp h)
  letI : Infinite (GermOf U S) := Infinite.of_injective _ hinj
  haveI : Nonempty (GermOf U S) := Infinite.nonempty _
  intro hc
  obtain ⟨a,ha⟩ := exists_surjective_nat (GermOf U S)
  let φ : FormulaAt 2 := (Language.BoundedFormula.equal (.var (.inr 0)) (.var (.inr 1))).not
  have eval (i : ℕ) (x : GermOf U S) :
      realizes φ (Fin.snoc (fun _ : Fin 1 => a i) x) ↔ a i ≠ x := by
    rw [realizes_not]
    rfl
  have hf (n : ℕ) : ∃ x, ∀ j < n, realizes φ (Fin.snoc (fun _ : Fin 1 => a j) x) := by
    obtain ⟨x,hx⟩ := (Set.finite_range (fun i : Fin n => a i)).exists_notMem
    exact ⟨x,fun j hj => (eval j x).mpr fun h => hx ⟨⟨j,hj⟩,h⟩⟩
  obtain ⟨x,hx⟩ := realizes_sequence_varying U hU (fun _ => 1) (fun j _ => a j) (fun _ => φ) hf
  obtain ⟨j,hj⟩ := ha x
  exact (eval j x).mp (hx j) hj

end
end YTheoryNIP.OrderPowerTypes
