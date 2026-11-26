import YTheoryNIP.OrderPowerTypes

/-! Finite coordinate positions in the Hilbert presentation of the ultrapower. -/

namespace YTheoryNIP.FinitePowerCoordinates

open NormFormula NormFormula.BanachUltrapower Filter
open OmittedColumnPower CoordinatePowerRelabel OrderPowerRelabel OrderPowerTypes
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 800000

variable {I J : Type*} [LinearOrder I] [OrderBot I] [NoMaxOrder I]
  [LinearOrder J] [OrderBot J] [NoMaxOrder J] (U : Ultrafilter ℕ)

local notation "G" => GermOf U
local notation "C" => OmittedColumn.Columns
abbrev AxisIndex (S : Type*) [LinearOrder S] [OrderBot S] := G S ⊕ G (C S)

local notation "Axes" => AxisIndex U

/-- Forget which copy of ℓ₂ an axis belongs to. -/
def label {S : Type*} [LinearOrder S] [OrderBot S] : Axes S → G S :=
  Sum.elim id (Germ.map Subtype.val)

private def cols (e : G I ≃ G J) (he : e ⊥ = ⊥) : G (C I) ≃ G (C J) :=
  (columnGerms U).trans ((columnsEquiv e he).trans (columnGerms U).symm)

/-- Relabel both rows and admissible columns using a bijection fixing the least point. -/
def axesEquiv (e : G I ≃ G J) (he : e ⊥ = ⊥) : Axes I ≃ Axes J :=
  e.sumCongr (cols U e he)

theorem label_axesEquiv (e : G I ≃ G J) (he : e ⊥ = ⊥) (v : Axes I) :
    label U (axesEquiv U e he v) = e (label U v) := by
  cases v with
  | inl => rfl
  | inr v =>
    change (columnGerms U (cols U e he v)).val = e (columnGerms U v).val
    unfold cols
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

theorem axesEquiv_symm (e : G I ≃ G J) (he : e ⊥ = ⊥) :
    (axesEquiv U e he).symm = axesEquiv U e.symm (e.symm_apply_eq.mpr he.symm) := by
  ext v
  apply (axesEquiv U e he).injective
  rw [Equiv.apply_symm_apply]
  cases v with
  | inl v =>
    change Sum.inl v = Sum.inl (e (e.symm v))
    rw [e.apply_symm_apply]
  | inr v =>
    let g := cols U e.symm (e.symm_apply_eq.mpr he.symm)
    change Sum.inr v = Sum.inr (cols U e he (g v))
    congr 1
    apply colGerm_injective U
    have hh := label_axesEquiv U e he (.inr (g v))
    have hg := label_axesEquiv U e.symm (e.symm_apply_eq.mpr he.symm) (.inr v)
    change Germ.map (Subtype.val : C J → J) (cols U e he (g v)) =
      e (Germ.map (Subtype.val : C I → I) (g v)) at hh
    change Germ.map (Subtype.val : C I → I) (g v) =
      e.symm (Germ.map (Subtype.val : C J → J) v) at hg
    rw [hh, hg, Equiv.apply_symm_apply]

/-- Span of the indicated axes with the entire invisible subspace included. -/
def supported {S : Type*} [LinearOrder S] [OrderBot S] (s : Set (G S)) : Submodule ℝ (Power (I := S) U) :=
  Submodule.span ℝ (indexedFamily U '' {v | label U v ∈ s}) ⊔ D U

theorem supported_mono {S : Type*} [LinearOrder S] [OrderBot S] {s t : Set (G S)} (h : s ⊆ t) :
    supported U s ≤ supported U t := by
  unfold supported
  apply sup_le_sup_right
  apply Submodule.span_mono
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,h hv,rfl⟩

omit [NoMaxOrder I] [NoMaxOrder J] in
theorem supported_axis (s : Set (G I)) (v : Axes I) (hv : label U v ∈ s) :
    indexedFamily U v ∈ supported U s := by
  let L : Submodule ℝ (Power (I := I) U) :=
    Submodule.span ℝ (indexedFamily U '' {v | label U v ∈ s})
  have h : indexedFamily U v ∈ L := Submodule.subset_span ⟨v,hv,rfl⟩
  have hle : L ≤ supported U s := le_sup_left
  exact hle h

omit [NoMaxOrder I] [NoMaxOrder J] in
theorem supported_inner_zero {s : Set (G I)} {z : Power (I := I) U} (hz : z ∈ supported U s)
    {v : Axes I} (hv : label U v ∉ s) : ⟪z, indexedFamily U v⟫ = 0 := by
  classical
  let K := (innerSL ℝ (indexedFamily U v)).toLinearMap.ker
  have h : supported U s ≤ K := by
    unfold supported
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change ⟪indexedFamily U v, indexedFamily U i⟫ = 0
      rw [orthonormal_iff_ite.mp (indexed_orthonormal U), if_neg]
      exact fun h => hv (h.symm ▸ hi)
    · intro z hz
      change ⟪indexedFamily U v,z⟫ = 0
      rw [real_inner_comm]
      exact (mem_D_iff U z).mp hz v
  have h' : ⟪indexedFamily U v, z⟫ = 0 := h hz
  rw [real_inner_comm]
  exact h'

def transport (e : G I ≃ G J) (he : e ⊥ = ⊥)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) :
    Power (I := I) U ≃ₗᵢ[ℝ] Power (I := J) U :=
  hilbertRelabel U (axesEquiv U e he) d

theorem transport_supported (e : G I ≃ G J) (he : e ⊥ = ⊥)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U)
    (s : Set (G I)) {z : Power (I := I) U} (hz : z ∈ supported U s) :
    transport U e he d z ∈ supported U (e '' s) := by
  let T := transport U e he d
  change z ∈ (supported U (e '' s)).comap T.toLinearEquiv.toLinearMap
  have hm : supported U s ≤ (supported U (e '' s)).comap T.toLinearEquiv.toLinearMap := by
    unfold supported
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change T (indexedFamily U v) ∈ supported U (e '' s)
      rw [show T (indexedFamily U v) = indexedFamily U (axesEquiv U e he v) from
        hilbertRelabel_axis U _ d v]
      apply supported_axis
      exact ⟨_,hv,(label_axesEquiv U e he v).symm⟩
    · intro x hx
      change T x ∈ supported U (e '' s)
      rw [show T x = (d ⟨x,hx⟩).val from hilbertRelabel_complement U _ d ⟨x,hx⟩]
      have hle : D (I := J) U ≤ supported U (e '' s) := le_sup_right
      exact hle (d ⟨x,hx⟩).property
  exact hm hz

theorem transport_symm_apply (e : G I ≃ G J) (he : e ⊥ = ⊥)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U) (z : Power (I := J) U) :
    (transport U e he d).symm z = transport U e.symm (e.symm_apply_eq.mpr he.symm) d.symm z := by
  unfold transport
  rw [hilbertRelabel_symm_apply, axesEquiv_symm]

/-- Two transports agreeing on the supported labels have identical actions on the position. -/
theorem transport_eq_on (e f : G I ≃ G J) (he : e ⊥ = ⊥) (hf : f ⊥ = ⊥)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U)
    (s : Set (G I)) (hef : Set.EqOn e f s) {z : Power (I := I) U} (hz : z ∈ supported U s) :
    transport U e he d z = transport U f hf d z := by
  let T := (transport U e he d).toLinearEquiv.toLinearMap
  let R := (transport U f hf d).toLinearEquiv.toLinearMap
  have h : supported U s ≤ LinearMap.ker (T - R) := by
    unfold supported
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change T (indexedFamily U v) - R (indexedFamily U v) = 0
      rw [sub_eq_zero]
      change hilbertRelabel U _ d (indexedFamily U v) = hilbertRelabel U _ d (indexedFamily U v)
      rw [hilbertRelabel_axis, hilbertRelabel_axis]
      congr 1
      cases v with
      | inl v => exact congrArg Sum.inl (hef hv)
      | inr v =>
        change Sum.inr (cols U e he v) = Sum.inr (cols U f hf v)
        congr 1
        apply colGerm_injective U
        exact (label_axesEquiv U e he (.inr v)).trans ((hef hv).trans (label_axesEquiv U f hf (.inr v)).symm)
    · intro x hx
      change T x - R x = 0
      rw [sub_eq_zero]
      exact (hilbertRelabel_complement U _ d ⟨x,hx⟩).trans
        (hilbertRelabel_complement U _ d ⟨x,hx⟩).symm
  exact sub_eq_zero.mp (h hz)

theorem axis_of_label (e : G I ≃ G J) (he : e ⊥ = ⊥) (v : Axes I) (w : Axes J)
    (hs : v.isLeft = w.isLeft) (h : e (label U v) = label U w) :
    axesEquiv U e he v = w := by
  rcases v with v | v <;> rcases w with w | w
  · exact congrArg Sum.inl h
  · cases hs
  · cases hs
  · change Sum.inr (cols U e he v) = Sum.inr w
    congr 1
    apply colGerm_injective U
    exact (label_axesEquiv U e he (.inr v)).trans h

private theorem inner_match {n : ℕ} (e : G I ≃ G J) (he : e ⊥ = ⊥)
    (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U)
    (a : Fin n → G I) {z : Power (I := I) U} (hz : z ∈ supported U (Set.range a))
    (v : Axes I) (w : Axes J) (hs : v.isLeft = w.isLeft)
    (h : ∀ k, label U v = a k ↔ label U w = e (a k)) :
    ⟪transport U e he d z, indexedFamily U w⟫ = ⟪z, indexedFamily U v⟫ := by
  by_cases hv : label U v ∈ Set.range a
  · obtain ⟨k,hk⟩ := hv
    have hw := (h k).mp hk.symm
    have hax := axis_of_label U e he v w hs (congrArg e hk.symm |>.trans hw.symm)
    rw [← hax, ← hilbertRelabel_axis U _ d v]
    exact (hilbertRelabel U (axesEquiv U e he) d).inner_map_map _ _
  · have hw : label U w ∉ e '' Set.range a := by
      rintro ⟨u,⟨k,rfl⟩,heq⟩
      exact hv ⟨k, ((h k).mpr heq.symm).symm⟩
    rw [supported_inner_zero U (transport_supported U e he d _ hz) hw, supported_inner_zero U hz hv]

private theorem q_le {n : ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (e : G I ≃ G J) (he : e ⊥ = ⊥) (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U)
    (a : Fin n → G I) (h : SameType a (e ∘ a))
    {z : Power (I := I) U} (hz : z ∈ supported U (Set.range a)) :
    qPower U (transport U e he d z) ≤ qPower U z := by
  obtain ⟨j, hj⟩ := exists_gt (⊥ : J)
  letI : Nonempty (G (CellGraph.Cell J)) := ⟨constIndex U ⟨⊥, j, hj⟩⟩
  unfold qPower
  apply ciSup_le
  intro r
  let l := pairRow U r
  let b := Germ.map (Subtype.val : C J → J) (pairColumn U r)
  obtain ⟨l',h₁⟩ := h.symm.extend U hU l
  obtain ⟨b',h₂⟩ := h₁.extend U hU b
  have hlt : l < b := (pair_indices U l b).mpr ⟨r,rfl,rfl⟩
  have hlt' : l' < b' := by
    have ht := h₂.lt_iff (Fin.last n).castSucc (Fin.last (n+1))
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at ht
    exact ht.mp hlt
  obtain ⟨p, hp₁, hp₂⟩ := (pair_indices U l' b').mp hlt'
  have hm₁ (k : Fin n) : pairRow U p = a k ↔ pairRow U r = e (a k) := by
    rw [hp₁]
    have ht := (h₂.eq_iff (Fin.last n).castSucc k.castSucc.castSucc).symm
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ht
  have hm₂ (k : Fin n) :
      Germ.map (Subtype.val : C I → I) (pairColumn U p) = a k ↔ b = e (a k) := by
    rw [hp₂]
    have ht := (h₂.eq_iff (Fin.last (n+1)) k.castSucc.castSucc).symm
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ht
  have hrow := inner_match U e he d a hz (.inl (pairRow U p)) (.inl (pairRow U r)) rfl hm₁
  have hcol := inner_match U e he d a hz (.inr (pairColumn U p)) (.inr (pairColumn U r)) rfl hm₂
  have hcoord : powerCoordinate U (transport U e he d z) r = powerCoordinate U z p :=
    congrArg₂ (· + ·) hrow hcol
  rw [hcoord]
  exact le_ciSup (bddAbove_powerCoordinate U z) p

/-- On finite matched positions the coordinate seminorms agree exactly. -/
theorem transport_q {n : ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (e : G I ≃ G J) (he : e ⊥ = ⊥) (d : D (I := I) U ≃ₗᵢ[ℝ] D (I := J) U)
    (a : Fin n → G I) (h : SameType a (e ∘ a))
    {z : Power (I := I) U} (hz : z ∈ supported U (Set.range a)) :
    qPower U (transport U e he d z) = qPower U z := by
  apply le_antisymm (q_le U hU e he d a h hz)
  let T := transport U e he d
  have hs : T z ∈ supported U (Set.range (e ∘ a)) := by
    rw [Set.range_comp]
    exact transport_supported U e he d _ hz
  have hh : SameType (e ∘ a) (e.symm ∘ (e ∘ a)) := by
    have heq : e.symm ∘ (e ∘ a) = a := funext fun k => e.symm_apply_apply _
    rw [heq]
    exact h.symm
  have h' := q_le U hU e.symm (e.symm_apply_eq.mpr he.symm) d.symm (e ∘ a) hh hs
  rw [← transport_symm_apply U e he d, T.symm_apply_apply] at h'
  exact h'

omit [NoMaxOrder I] in
/-- The union of the finite positions contains a dense linear subspace. -/
theorem algebraic_dense : Dense (supported (S := I) U Set.univ : Set (Power (I := I) U)) := by
  let W := supported (S := I) U Set.univ
  have hspan : Submodule.span ℝ (Set.range (indexedFamily U (I := I))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact supported_axis U Set.univ v trivial
  have hA : A (I := I) U ≤ W.topologicalClosure := Submodule.topologicalClosure_mono hspan
  have hD : D (I := I) U ≤ W.topologicalClosure :=
    (show D (I := I) U ≤ W from le_sup_right).trans (Submodule.le_topologicalClosure W)
  letI : CompleteSpace (A (I := I) U) := (isClosed_A (I := I) U).completeSpace_coe
  have htop : A (I := I) U ⊔ D U = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have ht : (⊤ : Submodule ℝ (Power (I := I) U)) ≤ W.topologicalClosure :=
    htop ▸ sup_le hA hD
  rw [dense_iff_closure_eq]
  exact congrArg (fun p : Submodule ℝ (Power (I := I) U) => (p : Set (Power (I := I) U))) (top_le_iff.mp ht)

omit [NoMaxOrder I] in
theorem exists_finite_support_subset {s : Set (G I)} (z : Power (I := I) U)
    (hz : z ∈ supported U s) :
    ∃ n, ∃ a : Fin n → G I, Set.range a ⊆ s ∧ z ∈ supported U (Set.range a) := by
  classical
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨t,ht,hxt⟩ := Submodule.mem_span_finite_of_mem_span hx
  have hpre (u : t) : ∃ v : Axes I, label U v ∈ s ∧ indexedFamily U v = u.val := by
    exact ht u.property
  choose v hm hv using hpre
  let E := (Fintype.equivFin ↥t).symm
  let a := fun k => label U (v (E k))
  have hle : D (I := I) U ≤ supported U (Set.range a) := le_sup_right
  refine ⟨_,a,?_,(supported U (Set.range a)).add_mem ?_ (hle hy)⟩
  · rintro _ ⟨k,rfl⟩
    exact hm (E k)
  have hsub : (t : Set (Power (I := I) U)) ⊆ supported U (Set.range a) := by
    intro w hw
    let u : t := ⟨w,hw⟩
    obtain ⟨k,hk⟩ := E.surjective u
    have hw' : indexedFamily U (v (E k)) = w := by rw [hk, hv]
    rw [← hw']
    exact supported_axis U _ _ ⟨k,rfl⟩
  exact Submodule.span_le.mpr hsub hxt

omit [NoMaxOrder I] in
theorem exists_finite_support (z : Power (I := I) U) (hz : z ∈ supported U Set.univ) :
    ∃ n, ∃ a : Fin n → G I, z ∈ supported U (Set.range a) := by
  obtain ⟨n,a,_,ha⟩ := exists_finite_support_subset U z hz
  exact ⟨n,a,ha⟩

end
end YTheoryNIP.FinitePowerCoordinates
