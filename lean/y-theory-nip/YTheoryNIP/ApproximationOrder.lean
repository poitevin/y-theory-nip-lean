import YTheoryNIP.TruncatedGaps

/-! Truncated finite positions give partial elementary matches on index germs. -/

namespace YTheoryNIP.ApproximationOrder

open Filter OmittedColumnPower OrderPowerTypes

noncomputable section

variable (U : Ultrafilter ℕ)

local notation "G" => GermOf U ℕ

private def germMap (p : ℕ → ℕ → ℕ) (x : G) : G :=
  x.liftOn (fun f => ((fun n => p n (f n)) : ℕ → ℕ))
    (fun _ _ h => Germ.coe_eq.mpr (h.mono fun n hn => congrArg (p n) hn))

def permPower (p : ℕ → Equiv.Perm ℕ) : G ≃ G where
  toFun := germMap U (fun n => p n)
  invFun := germMap U (fun n => (p n).symm)
  left_inv := fun x => Germ.inductionOn x fun f =>
    Germ.coe_eq.mpr (.of_forall fun n => (p n).symm_apply_apply (f n))
  right_inv := fun x => Germ.inductionOn x fun f =>
    Germ.coe_eq.mpr (.of_forall fun n => (p n).apply_symm_apply (f n))

theorem permPower_apply (p : ℕ → Equiv.Perm ℕ) (f : ℕ → ℕ) :
    permPower U p (f : G) = ((fun n => p n (f n)) : ℕ → ℕ) := rfl

theorem permPower_bot (p : ℕ → Equiv.Perm ℕ) (hp : ∀ n, p n 0 = 0) :
    permPower U p ⊥ = ⊥ :=
  Germ.coe_eq.mpr (.of_forall hp)

/-- The labels eventually in the designated finite sets. -/
def internalLabels (S : ℕ → Finset ℕ) : Set G :=
  fun x => x.liftOn (fun f => ∀ᶠ n in U, f n ∈ S n) (fun _ _ h =>
    propext (Filter.eventually_congr (h.mono fun _ he => he ▸ Iff.rfl)))

theorem internalLabels_mem {S : ℕ → Finset ℕ} {f : ℕ → ℕ} :
    (f : G) ∈ internalLabels U S ↔ ∀ᶠ n in U, f n ∈ S n := Iff.rfl

theorem matches_internal (hU : (U : Filter ℕ) ≤ atTop) (S T : ℕ → Finset ℕ)
    (f : ∀ n, ↥(↑(S n) : Set ℕ) ≃o ↥(↑(T n) : Set ℕ))
    (hg : ∀ n, TruncatedGaps.Match (n+1) (f n))
    (p : ℕ → Equiv.Perm ℕ) (hp : ∀ n (i : ↥(↑(S n) : Set ℕ)), p n i.val = (f n i).val) :
    ∀ {m : ℕ} (a : Fin m → G), Set.range a ⊆ internalLabels U S →
      SameType a (permPower U p ∘ a) := by
  intro m a ha φ
  have hr (i : Fin m) : ∃ v : ℕ → ℕ, (v : G) = a i :=
    Germ.inductionOn (a i) (fun v => ⟨v,rfl⟩)
  choose v hv using hr
  have hleft (i : Fin m) : ∀ᶠ n in U, v i n ∈ S n := by
    apply (internalLabels_mem U).mp
    rw [hv]
    exact ha ⟨i,rfl⟩
  have hpred (x : ℕ) (hx : ⊥ < x) : ∃ y, Order.succ y = x := by
    cases x with
    | zero => exact (lt_irrefl _ hx).elim
    | succ k => exact ⟨k,rfl⟩
  obtain ⟨L,hL⟩ := DiscreteOrderTheory.formula_has_bound hpred hpred φ
  have hlarge : ∀ᶠ n in U, L ≤ n := hU (eventually_ge_atTop L)
  have hfactor : ∀ᶠ n in U, realizes φ (fun i => v i n) ↔ realizes φ (fun i => p n (v i n)) := by
    filter_upwards [Filter.eventually_all.mpr hleft,hlarge] with n hn hnL
    let w (i : Fin m) : ↥(↑(S n) : Set ℕ) := ⟨v i n,hn i⟩
    have hh := (hg n).orderMatch (by omega) w
    have hmap : (fun i => p n (v i n)) = fun i => (f n (w i)).val :=
      funext (fun i => hp n (w i))
    rw [hmap]
    exact hL _ _ (fun i j k hk => hh i j k (by omega))
  have hA : a = fun i => (v i : G) := (funext hv).symm
  rw [hA]
  have hB : permPower U p ∘ (fun i => (v i : G)) =
      fun i => (((fun n => p n (v i n)) : ℕ → ℕ) : G) := funext fun i => permPower_apply U p (v i)
  rw [hB, realizes_germ, realizes_germ]
  exact Filter.eventually_congr hfactor

end
end YTheoryNIP.ApproximationOrder
