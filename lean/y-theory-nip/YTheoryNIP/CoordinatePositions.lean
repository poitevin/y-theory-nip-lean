import YTheoryNIP.FinitePowerCoordinates

/-! Extending finite order positions while preserving the previously matched labels. -/

namespace YTheoryNIP.CoordinatePositions

open Filter OmittedColumnPower OrderPowerTypes CoordinatePowerRelabel OrderPowerRelabel

noncomputable section

variable {I J : Type*} [LinearOrder I] [OrderBot I]
  [LinearOrder J] [OrderBot J] (U : Ultrafilter ℕ)

local notation "G" => GermOf U

/-- The bijection is auxiliary. Its restriction to the finite tuple preserves the full order type. -/
structure Position where
  size : ℕ
  left : Fin size → G I
  labels : G I ≃ G J
  bot_eq : labels ⊥ = ⊥
  same : SameType left (labels ∘ left)

variable {U}

def Position.Extends (s t : Position (I := I) (J := J) U) : Prop :=
  Set.range s.left ⊆ Set.range t.left ∧ Set.EqOn s.labels t.labels (Set.range s.left)

theorem Position.Extends.refl (s : Position (I := I) (J := J) U) : s.Extends s :=
  ⟨Set.Subset.rfl, fun _ _ => rfl⟩

theorem Position.Extends.trans {p q r : Position (I := I) (J := J) U}
    (h : p.Extends q) (h' : q.Extends r) : p.Extends r :=
  ⟨h.1.trans h'.1, fun _ z => (h.2 z).trans (h'.2 (h.1 z))⟩

theorem Position.Extends.right {p q : Position (I := I) (J := J) U} (h : p.Extends q) :
    p.labels '' Set.range p.left ⊆ q.labels '' Set.range q.left := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,h.1 hz,(h.2 hz).symm⟩

theorem Position.append (s : Position (I := I) (J := J) U) (x : G I) (y : G J)
    (h : SameType (Fin.snoc s.left x) (Fin.snoc (s.labels ∘ s.left) y)) :
    ∃ t : Position (I := I) (J := J) U, s.Extends t ∧ x ∈ Set.range t.left ∧ t.labels x = y := by
  classical
  have hmatch (k : Fin s.size) : x = s.left k ↔ y = s.labels (s.left k) := by
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] using
      h.eq_iff (Fin.last s.size) k.castSucc
  have hbot : x = ⊥ ↔ y = ⊥ := by
    simpa only [Fin.snoc_last] using h.bot_iff (Fin.last s.size)
  let e := s.labels.trans (Equiv.swap (s.labels x) y)
  have hy : e x = y := Equiv.swap_apply_left _ _
  have he (k : Fin s.size) : e (s.left k) = s.labels (s.left k) := by
    by_cases eq : s.labels x = y
    · change Equiv.swap (s.labels x) y (s.labels (s.left k)) = _
      rw [eq, Equiv.swap_self]
      rfl
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h'
        exact eq (h'.symm.trans ((hmatch k).mp (s.labels.injective h').symm).symm)
      · intro h'
        exact eq ((congrArg s.labels ((hmatch k).mpr h'.symm)).trans h')
  have hb : e ⊥ = ⊥ := by
    by_cases hx : x = ⊥
    · rw [← hx, hy]
      exact hbot.mp hx
    · change Equiv.swap (s.labels x) y (s.labels ⊥) = _
      rw [Equiv.swap_apply_of_ne_of_ne (fun hz => hx (s.labels.injective hz).symm)
        (fun hz => hx (hbot.mpr (hz.symm.trans s.bot_eq))), s.bot_eq]
  have hc : e ∘ Fin.snoc s.left x = Fin.snoc (s.labels ∘ s.left) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Function.comp_apply, Fin.snoc_last] using hy
    · simpa only [Function.comp_apply, Fin.snoc_castSucc] using he j
  let t : Position (I := I) (J := J) U := ⟨s.size+1, Fin.snoc s.left x,e,hb,by rw [hc]; exact h⟩
  refine ⟨t, ⟨?_,?_⟩, ⟨Fin.last s.size,by simp [t]⟩, hy⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨k.castSucc,by simp [t]⟩
  · rintro _ ⟨k,rfl⟩
    exact (he k).symm

theorem Position.extendLeft (s : Position (I := I) (J := J) U) (hU : (U : Filter ℕ) ≤ atTop)
    (x : G I) : ∃ t : Position (I := I) (J := J) U, s.Extends t ∧ x ∈ Set.range t.left := by
  obtain ⟨y,hy⟩ := s.same.extend U hU x
  obtain ⟨t,ht,hx,_⟩ := s.append x y hy
  exact ⟨t,ht,hx⟩

theorem Position.extendRight (s : Position (I := I) (J := J) U) (hU : (U : Filter ℕ) ≤ atTop)
    (y : G J) :
    ∃ t : Position (I := I) (J := J) U, s.Extends t ∧ y ∈ t.labels '' Set.range t.left := by
  obtain ⟨x,hx⟩ := s.same.symm.extend U hU y
  obtain ⟨t,ht,hx',hy⟩ := s.append x y hx.symm
  exact ⟨t,ht,x,hx',hy⟩

theorem Position.extendFinsetLeft (s : Position (I := I) (J := J) U) (hU : (U : Filter ℕ) ≤ atTop)
    (l : Finset (G I)) : ∃ t : Position (I := I) (J := J) U, s.Extends t ∧ ↑l ⊆ Set.range t.left := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨s,.refl s,by simp⟩
  | insert x l _ ih =>
    obtain ⟨q,hq,hl⟩ := ih
    obtain ⟨t,ht,hx⟩ := q.extendLeft hU x
    exact ⟨t,hq.trans ht, by simpa using Set.insert_subset hx (hl.trans ht.1)⟩

theorem Position.extendFinsetRight (s : Position (I := I) (J := J) U) (hU : (U : Filter ℕ) ≤ atTop)
    (l : Finset (G J)) :
    ∃ t : Position (I := I) (J := J) U, s.Extends t ∧ ↑l ⊆ t.labels '' Set.range t.left := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨s,.refl s,by simp⟩
  | insert x l _ ih =>
    obtain ⟨q,hq,hl⟩ := ih
    obtain ⟨t,ht,hx⟩ := q.extendRight hU x
    exact ⟨t,hq.trans ht, by simpa using Set.insert_subset hx (hl.trans ht.right)⟩

end
end YTheoryNIP.CoordinatePositions
