import YTheoryNIP.ElementaryCoordinateEmbedding

/-! Recovery of the order map from an elementary map of cell graphs. -/

namespace YTheoryNIP.ElementaryCellMap

open FirstOrder CellGraph OrderRelativization OrderPresentation OmittedColumn
open ElementaryCoordinateEmbedding
open scoped FirstOrder

noncomputable section

theorem map_succ {I J : Type*} [LinearOrder I] [NoMaxOrder I] [SuccOrder I]
    [LinearOrder J] [SuccOrder J] (f : ElementaryOrderMap I J) (i : I) :
    f (Order.succ i) = Order.succ (f i) :=
  Order.succ_eq_of_covBy (map_covBy f (Order.covBy_succ i)) |>.symm

def orderStructureIso {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B) :
    @Language.Equiv orderLanguage A B (structureOfOrder A) (structureOfOrder B) := by
  letI := structureOfOrder A
  letI := structureOfOrder B
  exact { toEquiv := e.toEquiv
          map_fun' f := nomatch f
          map_rel' := by
            intro n r a
            cases r
            exact e.lt_iff_lt }

variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I] [SuccOrder I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J] [SuccOrder J]

def cells (f : ElementaryOrderMap I J) (e : Cell I) : Cell J :=
  ⟨f e.row, f e.col, (lt_iff f).mpr e.row_lt_col⟩

private def columnsIso (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] [SuccOrder S] :
    @Language.Equiv orderLanguage (Row (Cell S)) (Columns S) (orderStructure _) (structureOfOrder (Columns S)) := by
  letI := structureOfOrder (Columns S)
  exact { toEquiv := StepOne.firstRowOrderIso.toEquiv
          map_fun' f := nomatch f
          map_rel' := by
            intro n r a
            cases r
            have h : ![a 0,a 1] = a := by funext i; fin_cases i <;> rfl
            exact (StepOne.firstRowOrderIso.map_rel_iff (a := a 0) (b := a 1)).trans (h ▸ Iff.rfl) }

variable (g : Cell I ↪ₑ[CellGraph.language] Cell J)

def tail : ElementaryOrderMap (Columns I) (Columns J) := by
  letI := structureOfOrder (Columns I)
  letI := structureOfOrder (Columns J)
  exact (columnsIso J).toElementaryEmbedding.comp ((mapRow g).comp (columnsIso I).symm.toElementaryEmbedding)

theorem tail_value (j : Columns I) :
    (tail g j).val = (g (firstRowCell j.property)).col := rfl

/-- The elementary order map is obtained by conjugating the first-row map by successor. -/
def recoverOrder (hI : ModelsNat I) (hJ : ModelsNat J) : ElementaryOrderMap I J := by
  letI := structureOfOrder I
  letI := structureOfOrder J
  letI := structureOfOrder (Columns I)
  letI := structureOfOrder (Columns J)
  exact (orderStructureIso (StepFour.successorColumnsIso hJ).symm).toElementaryEmbedding.comp
    ((tail g).comp (orderStructureIso (StepFour.successorColumnsIso hI)).toElementaryEmbedding)

theorem recoverOrder_succ (hI : ModelsNat I) (hJ : ModelsNat J) (i : I) :
    Order.succ (recoverOrder g hI hJ i) = (tail g (StepFour.successorColumnsIso hI i)).val :=
  congrArg Subtype.val ((StepFour.successorColumnsIso hJ).apply_symm_apply _)

private theorem tail_covBy (S : Type*) [LinearOrder S] [OrderBot S] [NoMaxOrder S] [SuccOrder S]
    {a b : Columns S} (h : a ⋖ b) : a.val ⋖ b.val := by
  refine ⟨h.lt, ?_⟩
  intro c hac hcb
  let d : Columns S := ⟨c, a.property.trans hac⟩
  exact h.2 (show a < d from hac) (show d < b from hcb)

theorem recoverOrder_on_tail (hI : ModelsNat I) (hJ : ModelsNat J) (i : Columns I) :
    recoverOrder g hI hJ i.val = (tail g i).val := by
  let j := StepFour.successorColumnsIso hI i.val
  have h : i ⋖ j := ⟨Order.lt_succ _, fun k hk => (Order.covBy_succ i.val).2 hk⟩
  have hs := Order.succ_eq_of_covBy (tail_covBy J (map_covBy (tail g) h))
  exact Order.succ_strictMono.injective ((recoverOrder_succ g hI hJ i.val).trans hs.symm)

private theorem first_row_image (j : Columns I) :
    g (firstRowCell j.property) = firstRowCell (tail g j).property := by
  have hh := (mapRow g (⟨firstRowCell j.property, (realize_thetaFirstRow _).mpr rfl⟩)).property
  exact Cell.ext ((realize_thetaFirstRow _).mp hh) (tail_value g j).symm

/-- Both recovered parameters are preserved, including when their values coincide. -/
theorem cell_eq (hI : ModelsNat I) (hJ : ModelsNat J) (e : Cell I) :
    g e = cells (recoverOrder g hI hJ) e := by
  let f := recoverOrder g hI hJ
  let j : Columns I := ⟨e.col, bot_lt_of_lt e.row_lt_col⟩
  have hp (k : Columns I) : (g (firstRowCell k.property)).col = f k.val :=
    (tail_value g k).symm.trans (recoverOrder_on_tail g hI hJ k).symm
  by_cases h : e.row = ⊥
  · have he : e = firstRowCell j.property := Cell.ext h rfl
    exact Cell.ext (by
      change (g e).row = f e.row
      rw [h, ElementaryCoordinateEmbedding.map_bot]
      exact (congrArg Cell.row (congrArg g he)).trans
        (congrArg Cell.row (first_row_image g j)))
      ((congrArg Cell.col (congrArg g he)).trans (hp j))
  · let si := StepFour.successorColumnsIso hI e.row
    let p := firstRowCell j.property
    let q := firstRowCell si.property
    have hr : recovers.Realize ![e,p,q] := (realize_recovers_of_offFirstRow _ _ _ h).mpr ⟨rfl,rfl⟩
    have ht := (g.map_formula recovers ![e,p,q]).mpr hr
    rw [show g ∘ (![e,p,q] : Fin 3 → Cell I) = ![g e,g p,g q] by
      funext i; fin_cases i <;> rfl] at ht
    have ho : (g e).row ≠ ⊥ := fun he =>
      ((realize_recovers_iff_conditions _ _ _).mp ht).1 ((realize_thetaFirstRow _).mpr he)
    obtain ⟨hc,hs⟩ := (realize_recovers_of_offFirstRow _ _ _ ho).mp ht
    refine Cell.ext (Order.succ_strictMono.injective ?_) ?_
    · exact (congrArg Cell.col hs).symm.trans ((hp si).trans (map_succ f e.row))
    · exact (congrArg Cell.col hc).symm.trans (hp j)

end
end YTheoryNIP.ElementaryCellMap
