import YTheoryNIP.OrderRelativization

/-! The image of an elementary subgraph of the triangular cell graph. -/

namespace YTheoryNIP.StepOne

open FirstOrder CellGraph OrderRelativization
open scoped FirstOrder

noncomputable section

private abbrev G := CellGraph.language

private theorem exists_mapped_tuple {A B α γ : Type*} [G.Structure A] [G.Structure B] [Finite γ]
    (f : A ↪ₑ[G] B) (φ : G.Formula (α ⊕ γ)) (v : α → A)
    (h : ∃ b : γ → B, φ.Realize (Sum.elim (f ∘ v) b)) :
    ∃ a : γ → A, φ.Realize (Sum.elim (f ∘ v) (f ∘ a)) := by
  have hb : (φ.iExs γ).Realize (f ∘ v) := Language.Formula.realize_iExs.mpr h
  obtain ⟨a, ha⟩ := Language.Formula.realize_iExs.mp ((f.map_formula _ v).mp hb)
  refine ⟨a, ?_⟩
  have he : f ∘ Sum.elim v a = Sum.elim (f ∘ v) (f ∘ a) := by
    funext i
    cases i <;> rfl
  rw [← he]
  exact (f.map_formula φ _).mpr ha

/-- Reflect a single existential witness, keeping parameters fixed and
returning the entire formula evaluated in the ambient structure. -/
theorem exists_mapped_witness {A B α : Type*} [G.Structure A] [G.Structure B]
    (f : A ↪ₑ[G] B) (φ : G.Formula (α ⊕ Unit)) (v : α → A)
    (h : ∃ b : B, φ.Realize (Sum.elim (f ∘ v) (fun _ => b))) :
    ∃ a : A, φ.Realize (Sum.elim (f ∘ v) (fun _ => f a)) := by
  have hb : (φ.iExs Unit).Realize (f ∘ v) := by
    rw [Language.Formula.realize_iExs]
    obtain ⟨b, hb⟩ := h
    exact ⟨fun _ => b, hb⟩
  have ha := (f.map_formula (φ.iExs Unit) v).mp hb
  rw [Language.Formula.realize_iExs] at ha
  obtain ⟨w, hw⟩ := ha
  refine ⟨w (), ?_⟩
  have he : f ∘ Sum.elim v w = Sum.elim (f ∘ v) (fun _ : Unit => f (w ())) := by
    funext i
    rcases i with i | ⟨⟩ <;> rfl
  rw [← he]
  exact (f.map_formula φ _).mpr hw

variable {I A : Type*} [LinearOrder I] [OrderBot I] [SuccOrder I] [NoMaxOrder I]
  [G.Structure A] (f : A ↪ₑ[G] Cell I)

/-- The manuscript's (J), using the image of the graph map. The first-row
condition in its image is automatic by elementary reflection. -/
def recoveredIndices : Set I :=
  {j | j = ⊥ ∨ ∃ h : ⊥ < j, firstRowCell h ∈ Set.range f}

omit [SuccOrder I] [NoMaxOrder I] in
theorem bot_mem_recoveredIndices : (⊥ : I) ∈ recoveredIndices f := Or.inl rfl

omit [SuccOrder I] [NoMaxOrder I] in
theorem firstRow_mem_image_iff (j : I) (hj : ⊥ < j) :
    firstRowCell hj ∈ Set.range f ↔ j ∈ recoveredIndices f := by
  constructor
  · exact fun h => Or.inr ⟨hj, h⟩
  · rintro (h | ⟨_, h⟩)
    · exact (hj.ne' h).elim
    · exact h

theorem firstRow_mem_image_iff_row_image (j : I) (hj : ⊥ < j) :
    firstRowCell hj ∈ Set.range f ↔
      (⟨firstRowCell hj, (realize_thetaFirstRow _).mpr rfl⟩ : Row (Cell I)) ∈
        Set.range (mapRow f) := by
  constructor
  · rintro ⟨a, ha⟩
    have hv : f ∘ (![a] : Fin 1 → A) = ![firstRowCell hj] := by
      funext k
      fin_cases k
      exact ha
    have hp : thetaFirstRow.Realize ![a] := (f.map_formula thetaFirstRow ![a]).mp
      (hv.symm ▸ (realize_thetaFirstRow _).mpr rfl)
    exact ⟨⟨a, hp⟩, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩

private def firstRowIso : Row (Cell I) ≃ {j : I // ⊥ < j} where
  toFun p := ⟨p.val.col, bot_lt_of_lt p.val.row_lt_col⟩
  invFun j := ⟨firstRowCell j.property, (realize_thetaFirstRow _).mpr rfl⟩
  left_inv p := Subtype.ext (Cell.ext ((realize_thetaFirstRow p.val).mp p.property).symm rfl)
  right_inv _ := rfl

private theorem rowRel_iff (p q : Row (Cell I)) :
    Language.Structure.RelMap (L := G) (M := Row (Cell I)) Relation.parallel ![p, q] ↔ p.val.col < q.val.col := by
  change thetaEarlier.Realize ![p.val, q.val] ↔ _
  rw [realize_thetaEarlier]
  simp [((realize_thetaFirstRow p.val).mp p.property), ((realize_thetaFirstRow q.val).mp q.property)]

/-- A cell's column in the first row defines the order there. -/
def firstRowOrderIso :
    RelIso (fun p q : Row (Cell I) =>
      Language.Structure.RelMap (L := G) (M := Row (Cell I)) Relation.parallel ![p, q])
      (fun j k : {j : I // ⊥ < j} => j.val < k.val) where
  toEquiv := firstRowIso
  map_rel_iff' := fun {a b} => (rowRel_iff a b).symm

-- These order formulas are evaluated on the first-row structures from Theorem 3.4.
private def ltAt {α : Type*} {n : ℕ} (x y : α ⊕ Fin n) : G.BoundedFormula α n :=
  Language.Relations.boundedFormula₂ (L := G) Relation.parallel (.var x) (.var y)

private def leastFormula : G.Formula (Unit ⊕ Unit) :=
  (ltAt (.inr 0) (.inl (.inr ()))).not.all

private def successorFormula : G.Formula (Unit ⊕ Unit) :=
  ltAt (.inl (.inl ())) (.inl (.inr ())) ⊓
    ((ltAt (.inl (.inl ())) (.inr 0) ⊓ ltAt (.inr 0) (.inl (.inr ()))).not).all

private def predecessorFormula : G.Formula (Unit ⊕ Unit) :=
  successorFormula.relabel (Sum.elim Sum.inr Sum.inl)

private theorem realize_ltAt {α : Type*} {n : ℕ}
    (v : α → Row (Cell I)) (xs : Fin n → Row (Cell I)) (x y : α ⊕ Fin n) :
    (ltAt x y).Realize v xs ↔
      (Sum.elim v xs x).val.col < (Sum.elim v xs y).val.col := by
  rw [ltAt, Language.BoundedFormula.realize_rel₂]
  exact rowRel_iff _ _

private theorem leastFormula_iff (v : Unit → Row (Cell I)) (x : Row (Cell I)) :
    leastFormula.Realize (Sum.elim v (fun _ => x)) ↔
      ∀ y : Row (Cell I), ¬ y.val.col < x.val.col := by
  have h (z : Row (Cell I)) : @Fin.snoc 0 (fun _ : Fin 1 => Row (Cell I)) default z 0 = z := by
    exact @Fin.snoc_last 0 (fun _ : Fin 1 => Row (Cell I)) z default
  simp [leastFormula, Language.Formula.Realize, realize_ltAt, h]

private theorem successorFormula_iff (x y : Row (Cell I)) :
    successorFormula.Realize (Sum.elim (fun _ => x) (fun _ => y)) ↔
      x.val.col < y.val.col ∧ ∀ z : Row (Cell I),
        ¬ (x.val.col < z.val.col ∧ z.val.col < y.val.col) := by
  simp only [successorFormula, Language.Formula.Realize, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_not, realize_ltAt,
    Sum.elim_inl, Sum.elim_inr]
  have h (z : Row (Cell I)) : @Fin.snoc 0 (fun _ : Fin 1 => Row (Cell I)) default z 0 = z :=
    @Fin.snoc_last 0 (fun _ : Fin 1 => Row (Cell I)) z default
  simp only [h]

private theorem column_cover_of_successorFormula (x y : Row (Cell I))
    (h : successorFormula.Realize (Sum.elim (fun _ => x) (fun _ => y))) :
    Order.succ x.val.col = y.val.col := by
  obtain ⟨hlt, hinter⟩ := (successorFormula_iff x y).mp h
  have hle := Order.succ_le_of_lt hlt
  refine le_antisymm hle (le_of_not_gt ?_)
  intro hs
  let p : Row (Cell I) :=
    ⟨firstRowCell (bot_lt_of_lt (Order.lt_succ x.val.col)), (realize_thetaFirstRow _).mpr rfl⟩
  exact hinter p ⟨Order.lt_succ _, hs⟩

theorem firstSuccessor_mem_recoveredIndices :
    Order.succ (⊥ : I) ∈ recoveredIndices f := by
  have hr : Nonempty (Row A) := by
    let φ' : G.Formula (A ⊕ Unit) := thetaFirstRow.relabel (fun _ => Sum.inr ())
    obtain ⟨a, ha⟩ := exists_mapped_witness f φ' id (by
      refine ⟨corner, ?_⟩
      simp only [φ', Language.Formula.realize_relabel]
      exact (realize_thetaFirstRow _).mpr rfl)
    have hv : f ∘ (![a] : Fin 1 → A) = ![f a] := by
      funext k
      fin_cases k
      rfl
    have hfa : thetaFirstRow.Realize ![f a] := by
      simp only [φ', Language.Formula.realize_relabel] at ha
      exact ha
    rw [← hv] at hfa
    exact ⟨⟨a, (f.map_formula thetaFirstRow ![a]).mp hfa⟩⟩
  let a := Classical.choice hr
  let p : Row (Cell I) := ⟨corner, (realize_thetaFirstRow _).mpr rfl⟩
  obtain ⟨b, hb⟩ := exists_mapped_witness (mapRow f) leastFormula (fun _ : Unit => a) (by
    refine ⟨p, (leastFormula_iff _ _).mpr ?_⟩
    intro y
    exact not_lt_of_ge (Order.succ_le_of_lt (bot_lt_of_lt y.val.row_lt_col)))
  have h := (leastFormula_iff _ _).mp hb p
  have hcol := (Order.succ_le_of_lt (bot_lt_of_lt ((mapRow f b).val.row_lt_col))).antisymm
    (le_of_not_gt h)
  have hp : mapRow f b = p := Subtype.ext
    (Cell.ext ((realize_thetaFirstRow _).mp (mapRow f b).property) hcol.symm)
  apply (firstRow_mem_image_iff f _ (Order.lt_succ _)).mp
  exact (firstRow_mem_image_iff_row_image f _ _).mpr ⟨b, hp⟩

private def rowPoint {j : I} (hj : ⊥ < j) : Row (Cell I) :=
  ⟨firstRowCell hj, (realize_thetaFirstRow _).mpr rfl⟩

private theorem row_ext (x y : Row (Cell I)) (h : x.val.col = y.val.col) : x = y :=
  Subtype.ext (Cell.ext (((realize_thetaFirstRow _).mp x.property).trans
    ((realize_thetaFirstRow _).mp y.property).symm) h)

private theorem column_mem (a : Row A) : (mapRow f a).val.col ∈ recoveredIndices f := by
  let b := mapRow f a
  have h : ⊥ < b.val.col := bot_lt_of_lt b.val.row_lt_col
  apply (firstRow_mem_image_iff f _ h).mp
  refine ⟨a.val, ?_⟩
  exact congrArg Subtype.val (row_ext b (rowPoint h) rfl)

theorem succ_mem_recoveredIndices {j : I} (hj : j ∈ recoveredIndices f) :
    Order.succ j ∈ recoveredIndices f := by
  rcases hj with h | ⟨hj, hm⟩
  · rw [h]
    exact firstSuccessor_mem_recoveredIndices f
  obtain ⟨a, ha⟩ := (firstRow_mem_image_iff_row_image f j hj).mp hm
  have hsj : ⊥ < Order.succ j := bot_lt_of_lt (Order.lt_succ j)
  obtain ⟨b, hb⟩ := exists_mapped_witness (mapRow f) successorFormula (fun _ : Unit => a) (by
    refine ⟨rowPoint hsj, (successorFormula_iff _ _).mpr ?_⟩
    change (mapRow f a).val.col < Order.succ j ∧
      (∀ z : Row (Cell I), ¬ ((mapRow f a).val.col < z.val.col ∧ z.val.col < Order.succ j))
    rw [congrArg (fun p : Row (Cell I) => p.val.col) ha]
    exact ⟨Order.lt_succ j, fun z hz => (Order.succ_le_of_lt hz.1).not_gt hz.2⟩)
  have hcol := column_cover_of_successorFormula _ _ hb
  change Order.succ (mapRow f a).val.col = (mapRow f b).val.col at hcol
  rw [congrArg (fun p : Row (Cell I) => p.val.col) ha] at hcol
  change Order.succ j = (mapRow f b).val.col at hcol
  rw [hcol]
  exact column_mem f b

variable [PredOrder I]

theorem pred_mem_recoveredIndices {j : I} (hj : j ∈ recoveredIndices f) :
    Order.pred j ∈ recoveredIndices f := by
  by_cases hp : Order.pred j = ⊥
  · rw [hp]
    exact bot_mem_recoveredIndices f
  have hpred : ⊥ < Order.pred j := bot_lt_iff_ne_bot.mpr hp
  have hj' : ⊥ < j := hpred.trans_le (Order.pred_le j)
  have hc : Order.pred j ⋖ j := Order.pred_covBy_of_not_isMin (not_isMin_of_lt hj')
  obtain ⟨a, ha⟩ := (firstRow_mem_image_iff_row_image f j hj').mp
    ((firstRow_mem_image_iff f j hj').mpr hj)
  obtain ⟨b, hb⟩ := exists_mapped_witness (mapRow f) predecessorFormula (fun _ : Unit => a) (by
    refine ⟨rowPoint hpred, ?_⟩
    rw [predecessorFormula, Language.Formula.realize_relabel]
    change successorFormula.Realize (Sum.elim (fun _ => rowPoint hpred) (fun _ => mapRow f a))
    apply (successorFormula_iff _ _).mpr
    change Order.pred j < (mapRow f a).val.col ∧
      (∀ z : Row (Cell I), ¬ (Order.pred j < z.val.col ∧ z.val.col < (mapRow f a).val.col))
    rw [congrArg (fun p : Row (Cell I) => p.val.col) ha]
    exact ⟨hc.lt, fun z hz => hc.2 hz.1 hz.2⟩)
  rw [predecessorFormula, Language.Formula.realize_relabel] at hb
  have hb' : successorFormula.Realize
      (Sum.elim (fun _ => mapRow f b) (fun _ => mapRow f a)) := hb
  have hcol := column_cover_of_successorFormula _ _ hb'
  change Order.succ (mapRow f b).val.col = (mapRow f a).val.col at hcol
  rw [congrArg (fun p : Row (Cell I) => p.val.col) ha] at hcol
  change Order.succ (mapRow f b).val.col = j at hcol
  have he : (mapRow f b).val.col = Order.pred j :=
    Order.succ_strictMono.injective (hcol.trans hc.succ_eq.symm)
  rw [← he]
  exact column_mem f b

/-- Successor is an order isomorphism from J onto its nonleast part. -/
def recoveredSuccIso :
    {i : I // i ∈ recoveredIndices f} ≃o {j : I // j ∈ recoveredIndices f ∧ ⊥ < j} := by
  let s (x : {i : I // i ∈ recoveredIndices f}) :
      {j : I // j ∈ recoveredIndices f ∧ ⊥ < j} :=
    ⟨Order.succ x.val, succ_mem_recoveredIndices f x.property, bot_lt_of_lt (Order.lt_succ _)⟩
  refine StrictMono.orderIsoOfSurjective s (fun a b hab => Order.succ_lt_succ hab) ?_
  intro j
  refine ⟨⟨Order.pred j.val, pred_mem_recoveredIndices f j.property.1⟩, Subtype.ext ?_⟩
  exact Order.succ_pred_of_not_isMin (not_isMin_of_lt j.property.2)

private def columnToRowEquiv :
    {j : I // j ∈ recoveredIndices f ∧ ⊥ < j} ≃ Row A :=
  (Equiv.ofBijective (fun a : Row A =>
    (⟨(mapRow f a).val.col, column_mem f a, bot_lt_of_lt (mapRow f a).val.row_lt_col⟩ :
      {j : I // j ∈ recoveredIndices f ∧ ⊥ < j})) (by
    constructor
    · intro a b h
      exact (mapRow f).injective (row_ext _ _ (congrArg Subtype.val h))
    · intro j
      obtain ⟨a, ha⟩ := (firstRow_mem_image_iff_row_image f j.val j.property.2).mp
        ((firstRow_mem_image_iff f j.val j.property.2).mpr j.property.1)
      exact ⟨a, Subtype.ext (congrArg (fun p : Row (Cell I) => p.val.col) ha)⟩)).symm

/-- The strict-order structure on J. -/
instance recoveredOrderStructure :
    G.Structure {i : I // i ∈ recoveredIndices f} where
  funMap f := nomatch f
  RelMap | .parallel, a => a 0 < a 1

/-- The successor of an index corresponds to the column of the corresponding
first-row point of the source model. -/
def recoveredRowIso : {i : I // i ∈ recoveredIndices f} ≃[G] Row A where
  toEquiv := (recoveredSuccIso f).toEquiv.trans (columnToRowEquiv f)
  map_fun' f := nomatch f
  map_rel' := by
    intro n r a
    cases r
    let g := (columnToRowEquiv f)
    let s := recoveredSuccIso f
    have hcol (j : {j : I // j ∈ recoveredIndices f ∧ ⊥ < j}) :
        (mapRow f (g j)).val.col = j.val := by
      exact congrArg Subtype.val (g.symm_apply_apply j)
    have hr := (mapRow f).map_rel Relation.parallel ![g (s (a 0)), g (s (a 1))]
    change Language.Structure.RelMap (L := G) Relation.parallel ![g (s (a 0)), g (s (a 1))] ↔
      a 0 < a 1
    rw [← hr]
    have hv : mapRow f ∘ ![g (s (a 0)), g (s (a 1))] =
        ![mapRow f (g (s (a 0))), mapRow f (g (s (a 1)))] := by
      funext k
      fin_cases k <;> rfl
    rw [hv, rowRel_iff, hcol, hcol]
    exact s.lt_iff_lt

theorem recoveredIndices_models_nat (h : Row A ⊨ G.completeTheory ℕ) :
    {i : I // i ∈ recoveredIndices f} ⊨ G.completeTheory ℕ :=
  ((recoveredRowIso f).toElementaryEmbedding.theory_model_iff _).mpr h

omit [PredOrder I] in
/-- The two defining parameter values for a non-first-row cell in the image
are themselves in the image. -/
theorem recovered_parameters_mem_image (a : A) (he : (f a).row ≠ ⊥) :
    firstRowCell (bot_lt_of_lt (f a).row_lt_col) ∈ Set.range f ∧
    firstRowCell (bot_lt_of_lt (Order.lt_succ (f a).row)) ∈ Set.range f := by
  let e := f a
  let p := firstRowCell (bot_lt_of_lt e.row_lt_col)
  let q := firstRowCell (bot_lt_of_lt (Order.lt_succ e.row))
  let ψ : G.Formula (Unit ⊕ Fin 2) := recovers.relabel ![Sum.inl (), Sum.inr 0, Sum.inr 1]
  obtain ⟨w, hw⟩ := exists_mapped_tuple f ψ (fun _ : Unit => a) (by
    refine ⟨![p, q], ?_⟩
    simp only [ψ, Language.Formula.realize_relabel]
    change recovers.Realize ![e,p,q]
    exact (realize_recovers_of_offFirstRow e p q he).mpr ⟨rfl, rfl⟩)
  simp only [ψ, Language.Formula.realize_relabel] at hw
  have hval : Sum.elim (f ∘ (fun _ : Unit => a)) (f ∘ w) ∘
      (![Sum.inl (), Sum.inr 0, Sum.inr 1] : Fin 3 → Unit ⊕ Fin 2) = ![e, f (w 0), f (w 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hval] at hw
  obtain ⟨h₁, h₂⟩ := (realize_recovers_of_offFirstRow e _ _ he).mp hw
  exact ⟨⟨w 0, h₁⟩, ⟨w 1, h₂⟩⟩

theorem indices_mem_of_cell_mem (e : Cell I) (hm : e ∈ Set.range f) :
    e.row ∈ recoveredIndices f ∧ e.col ∈ recoveredIndices f := by
  by_cases hrow : e.row = ⊥
  · have he : firstRowCell (bot_lt_of_lt e.row_lt_col) = e := Cell.ext hrow.symm rfl
    exact ⟨Or.inl hrow, Or.inr ⟨bot_lt_of_lt e.row_lt_col, he.symm ▸ hm⟩⟩
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨hcol, hsucc⟩ := recovered_parameters_mem_image f a hrow
  have hs : Order.succ (f a).row ∈ recoveredIndices f :=
    Or.inr ⟨bot_lt_of_lt (Order.lt_succ _), hsucc⟩
  exact ⟨Order.pred_succ (f a).row ▸ pred_mem_recoveredIndices f hs,
    Or.inr ⟨bot_lt_of_lt (f a).row_lt_col, hcol⟩⟩

omit [PredOrder I] in
/-- The reverse implication uses the manuscript's existential matrix,
including its universal least-element condition in the ambient graph. -/
theorem cell_mem_of_indices_mem (e : Cell I) (hi : e.row ∈ recoveredIndices f)
    (hj : e.col ∈ recoveredIndices f) : e ∈ Set.range f := by
  by_cases hrow : e.row = ⊥
  · have h : firstRowCell (bot_lt_of_lt e.row_lt_col) = e := Cell.ext hrow.symm rfl
    exact h ▸ (firstRow_mem_image_iff f _ (bot_lt_of_lt e.row_lt_col)).mpr hj
  let p := firstRowCell (bot_lt_of_lt e.row_lt_col)
  let q := firstRowCell (bot_lt_of_lt (Order.lt_succ e.row))
  obtain ⟨a, ha⟩ : p ∈ Set.range f := (firstRow_mem_image_iff f _ _).mpr hj
  obtain ⟨b, hb⟩ : q ∈ Set.range f :=
    (firstRow_mem_image_iff f _ _).mpr (succ_mem_recoveredIndices f hi)
  let ψ : G.Formula (Fin 2 ⊕ Unit) := recoveryWitness.relabel ![Sum.inr (), Sum.inl 0, Sum.inl 1]
  have hp : thetaFirstRow.Realize ![p] := (realize_thetaFirstRow _).mpr rfl
  have he : recovers.Realize ![e, p, q] :=
    (realize_recovers_of_offFirstRow e p q hrow).mpr ⟨rfl, rfl⟩
  have hv (z : Cell I) :
      Sum.elim (f ∘ (![a,b] : Fin 2 → A)) (fun _ : Unit => z) ∘
        (![Sum.inr (), Sum.inl 0, Sum.inl 1] : Fin 3 → Fin 2 ⊕ Unit) = ![z,p,q] := by
    funext i
    fin_cases i
    · rfl
    · exact ha
    · exact hb
  obtain ⟨w, hw⟩ := exists_mapped_witness f ψ ![a,b] (by
    refine ⟨e, ?_⟩
    simp only [ψ, Language.Formula.realize_relabel, hv]
    exact (realize_recoveryWitness_iff_recovers e p q hp).mpr he)
  simp only [ψ, Language.Formula.realize_relabel, hv] at hw
  have hr := (realize_recoveryWitness_iff_recovers (f w) p q hp).mp hw
  obtain ⟨x, hx, hu⟩ := existsUnique_cell_of_recovers he
  exact ⟨w, (hu _ hr).trans (hu _ he).symm⟩

theorem cell_mem_image_iff (e : Cell I) :
    e ∈ Set.range f ↔ e.row ∈ recoveredIndices f ∧ e.col ∈ recoveredIndices f :=
  ⟨indices_mem_of_cell_mem f e, fun h => cell_mem_of_indices_mem f e h.1 h.2⟩

end
end YTheoryNIP.StepOne
