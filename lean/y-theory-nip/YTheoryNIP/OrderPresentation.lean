import YTheoryNIP.OrderRelativization

/-! Least points, successors, and predecessors in models of the natural-number order. -/

namespace YTheoryNIP.OrderPresentation

open FirstOrder CellGraph OrderRelativization
open scoped FirstOrder

private abbrev L := orderLanguage

@[implicit_reducible] def structureOfOrder (I : Type*) [LT I] : L.Structure I where
  funMap f := nomatch f
  RelMap | .parallel, a => a 0 < a 1

private def ltFormula {n : ℕ} (i j : Fin n) : L.BoundedFormula Empty n :=
  Language.Relations.boundedFormula₂ (L := L) Relation.parallel (.var (.inr i)) (.var (.inr j))

private def leastSentence : L.Sentence := (ltFormula (n := 2) 1 0).not.all.ex

private def noMaxSentence : L.Sentence := (ltFormula (n := 2) 0 1).ex.all

private theorem realize_lt {I : Type*} [LT I] {n : ℕ} (i j : Fin n)
    (v : Empty → I) (xs : Fin n → I) :
    letI : L.Structure I := structureOfOrder I
    (ltFormula i j).Realize v xs ↔ xs i < xs j := by
  letI := structureOfOrder I
  change (ltFormula i j).Realize v xs ↔ _
  rw [ltFormula, Language.BoundedFormula.realize_rel₂]
  rfl

private theorem realize_least {I : Type*} [LT I] :
    @Language.Sentence.Realize L I (structureOfOrder I) leastSentence ↔
      ∃ a : I, ∀ b : I, ¬ b < a := by
  letI := structureOfOrder I
  change I ⊨ leastSentence ↔ _
  simp only [leastSentence, Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_not, realize_lt,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last,
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
    show (0 : Fin 1) = Fin.last 0 from rfl]

private theorem realize_noMax {I : Type*} [LT I] :
    @Language.Sentence.Realize L I (structureOfOrder I) noMaxSentence ↔
      ∀ a : I, ∃ b : I, a < b := by
  letI := structureOfOrder I
  change I ⊨ noMaxSentence ↔ _
  simp only [noMaxSentence, Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_all, realize_lt,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last,
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
    show (0 : Fin 1) = Fin.last 0 from rfl]

def ModelsNat (I : Type*) [LT I] : Prop :=
  @Language.Theory.Model L I (structureOfOrder I) (L.completeTheory ℕ)

theorem exists_least {I : Type*} [LinearOrder I] (h : ModelsNat I) :
    ∃ a : I, ∀ b : I, a ≤ b := by
  have hn : ℕ ⊨ leastSentence := (realize_least (I := ℕ)).mpr ⟨0, fun _ => Nat.not_lt_zero _⟩
  letI := structureOfOrder I
  obtain ⟨a, ha⟩ := (realize_least (I := I)).mp (h.realize_of_mem leastSentence hn)
  exact ⟨a, fun b => le_of_not_gt (ha b)⟩

@[implicit_reducible] noncomputable def orderBotOfModelsNat {I : Type*} [LinearOrder I] (h : ModelsNat I) : OrderBot I where
  bot := Classical.choose (exists_least h)
  bot_le := Classical.choose_spec (exists_least h)

theorem noMaxOfModelsNat {I : Type*} [LinearOrder I] (h : ModelsNat I) : NoMaxOrder I := by
  have hn : ℕ ⊨ noMaxSentence := (realize_noMax (I := ℕ)).mpr fun n => ⟨n+1, Nat.lt_succ_self _⟩
  letI := structureOfOrder I
  exact ⟨(realize_noMax (I := I)).mp (h.realize_of_mem noMaxSentence hn)⟩

private def successorSentence : L.Sentence :=
  ((ltFormula (n := 2) 0 1) ⊓
    ((ltFormula (n := 3) 0 2) ⊓ (ltFormula 2 1)).not.all).ex.all

private theorem realize_successor {I : Type*} [LT I] :
    @Language.Sentence.Realize L I (structureOfOrder I) successorSentence ↔
      ∀ a : I, ∃ b : I, a < b ∧ ∀ c : I, ¬ (a < c ∧ c < b) := by
  letI := structureOfOrder I
  change I ⊨ successorSentence ↔ _
  simp only [successorSentence, Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_inf,
    realize_lt, show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc,
    show (1 : Fin 2) = Fin.last 1 from rfl,
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    show (0 : Fin 1) = Fin.last 0 from rfl]

theorem exists_successor {I : Type*} [LinearOrder I] (h : ModelsNat I) (a : I) :
    ∃ b : I, a < b ∧ ∀ c : I, a < c → b ≤ c := by
  have hn : ℕ ⊨ successorSentence := (realize_successor (I := ℕ)).mpr fun n =>
    ⟨n+1, Nat.lt_succ_self _, fun c hc => (not_lt_of_ge (Nat.succ_le_of_lt hc.1)) hc.2⟩
  letI := structureOfOrder I
  obtain ⟨b,hb,hb'⟩ := (realize_successor (I := I)).mp
    (h.realize_of_mem successorSentence hn) a
  exact ⟨b,hb,fun c hc => le_of_not_gt fun hcb => hb' c ⟨hc,hcb⟩⟩

@[implicit_reducible] noncomputable def succOrderOfModelsNat {I : Type*} [LinearOrder I]
    (h : ModelsNat I) : SuccOrder I where
  succ a := Classical.choose (exists_successor h a)
  le_succ a := (Classical.choose_spec (exists_successor h a)).1.le
  max_of_succ_le := by
    intro a ha
    exact False.elim ((Classical.choose_spec (exists_successor h a)).1.not_ge ha)
  succ_le_of_lt := fun {a b} hab => (Classical.choose_spec (exists_successor h a)).2 b hab

private def predecessorSentence : L.Sentence :=
  ((ltFormula (n := 2) 1 0).ex.imp
    ((ltFormula (n := 2) 1 0) ⊓
      ((ltFormula (n := 3) 1 2) ⊓ (ltFormula 2 0)).not.all).ex).all

private theorem realize_predecessor {I : Type*} [LT I] :
    @Language.Sentence.Realize L I (structureOfOrder I)
      predecessorSentence ↔
      ∀ a : I, (∃ b : I, b < a) → ∃ b : I, b < a ∧ ∀ c : I, ¬ (b < c ∧ c < a) := by
  letI := structureOfOrder I
  change I ⊨ predecessorSentence ↔ _
  simp only [predecessorSentence, Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_not,
    Language.BoundedFormula.realize_inf, realize_lt,
    show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, Fin.snoc_castSucc,
    show (1 : Fin 2) = Fin.last 1 from rfl,
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    show (0 : Fin 1) = Fin.last 0 from rfl]

/-- Every point with a smaller point has an immediate predecessor. -/
theorem exists_predecessor {I : Type*} [LinearOrder I] (hI : ModelsNat I) {a b : I} (h : b < a) :
    ∃ c : I, c ⋖ a := by
  have hn : ℕ ⊨ predecessorSentence := (realize_predecessor (I := ℕ)).mpr (by
    intro a ha
    cases a with
    | zero =>
      obtain ⟨b, hb⟩ := ha
      exact (Nat.not_lt_zero b hb).elim
    | succ n =>
      exact ⟨n, Nat.lt_succ_self n, fun c hc =>
        (not_lt_of_ge (Nat.succ_le_of_lt hc.1)) hc.2⟩)
  letI := structureOfOrder I
  obtain ⟨c, hc, hh⟩ := (realize_predecessor (I := I)).mp
    (hI.realize_of_mem predecessorSentence hn) a ⟨b, h⟩
  exact ⟨c, hc, fun _ hcd hda => hh _ ⟨hcd, hda⟩⟩

end YTheoryNIP.OrderPresentation
