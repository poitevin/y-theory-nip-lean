import YTheoryNIP.SpectrumOrders
import YTheoryNIP.AutomorphismTopology
import Mathlib.GroupTheory.SemidirectProduct

/-! Target-indexed shifts on the convex block form of a discrete order. -/

namespace YTheoryNIP.OrderBlockAutomorphisms

open IndexBlocks SpectrumOrders
open scoped YTheoryNIP.AutomorphismGroup

noncomputable section

/-- The additive group of integer shifts, read multiplicatively by Lean's semidirect product. -/
abbrev Shifts (B : Type*) := Multiplicative (B → ℤ)

variable (B : Type*) [LinearOrder B]

/-- The action on shifts is pullback along the inverse order automorphism. -/
def shiftAction : (B ≃o B) →* MulAut (Shifts B) where
  toFun σ :=
    { toFun := fun a => Multiplicative.ofAdd (fun b => a.toAdd (σ.symm b))
      invFun := fun a => Multiplicative.ofAdd (fun b => a.toAdd (σ b))
      left_inv := by
        intro a
        change (fun b => a.toAdd (σ.symm (σ b))) = a.toAdd
        simp
      right_inv := by
        intro a
        change (fun b => a.toAdd (σ (σ.symm b))) = a.toAdd
        simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext a; rfl
  map_mul' := by intro σ τ; ext a; rfl

theorem shiftAction_apply (σ : B ≃o B) (a : Shifts B) (b : B) :
    (shiftAction B σ a).toAdd b = a.toAdd (σ.symm b) := rfl

abbrev BlockProduct := Shifts B ⋊[shiftAction B] (B ≃o B)

theorem mul_shift (p q : BlockProduct B) (c : B) :
    (p*q).left.toAdd c = p.left.toAdd c + q.left.toAdd (p.right.symm c) := rfl

theorem mul_order (p q : BlockProduct B) (b : B) :
    (p*q).right b = p.right (q.right b) := rfl

/-- Write an element of the initial block in the split order. -/
abbrev initial (n : ℕ) : SumOrder B := Sum.inlₗ n

/-- Write the integer coordinate in a noninitial block of the split order. -/
abbrev atBlock (b : B) (z : ℤ) : SumOrder B := Sum.inrₗ (toLex (b,z))

omit [LinearOrder B] in
theorem atBlock_eq_iff {b c : B} {z w : ℤ} :
    atBlock B b z = atBlock B c w ↔ b = c ∧ z = w := by
  change (Sum.inr (b,z) : ℕ ⊕ (B × ℤ)) = Sum.inr (c,w) ↔ _
  exact ⟨fun h => ⟨congrArg Prod.fst (Sum.inr.inj h), congrArg Prod.snd (Sum.inr.inj h)⟩,
    fun h => congrArg Sum.inr (Prod.ext h.1 h.2)⟩

private def lexShift (p : BlockProduct B) : (B ×ₗ ℤ) ≃o (B ×ₗ ℤ) where
  toFun x := toLex (p.right (ofLex x).1, (ofLex x).2 + p.left.toAdd (p.right (ofLex x).1))
  invFun x := toLex (p.right.symm (ofLex x).1, (ofLex x).2 - p.left.toAdd (ofLex x).1)
  left_inv x := by
    obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective x
    change toLex (p.right.symm (p.right b), z + p.left.toAdd (p.right b) - p.left.toAdd (p.right b)) =
      toLex (b,z)
    rw [p.right.symm_apply_apply, add_sub_cancel_right]
  right_inv x := by
    obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective x
    change toLex (p.right (p.right.symm b), z - p.left.toAdd b + p.left.toAdd (p.right (p.right.symm b))) =
      toLex (b,z)
    rw [p.right.apply_symm_apply, sub_add_cancel]
  map_rel_iff' := by
    intro x y
    obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective x
    obtain ⟨⟨c,w⟩,rfl⟩ := toLex.surjective y
    change toLex (p.right b,z + p.left.toAdd (p.right b)) ≤
      toLex (p.right c,w + p.left.toAdd (p.right c)) ↔ toLex (b,z) ≤ toLex (c,w)
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex, p.right.lt_iff_lt, p.right.injective.eq_iff]
    by_cases h : b = c
    · subst c
      rw [add_le_add_iff_right]
    · simp [h]

/-- The shift in a block is indexed by the target of the order automorphism. -/
def assemble (p : BlockProduct B) : SumOrder B ≃o SumOrder B :=
  (OrderIso.refl ℕ).sumLexCongr (lexShift B p)

theorem assemble_initial (p : BlockProduct B) (n : ℕ) :
    assemble B p (initial B n) = initial B n := rfl

theorem assemble_atBlock (p : BlockProduct B) (b : B) (z : ℤ) :
    assemble B p (atBlock B b z) =
      atBlock B (p.right b) (z + p.left.toAdd (p.right b)) := rfl

/-- Every automorphism fixes the initial natural-number block pointwise. -/
theorem fixes_initial (e : SumOrder B ≃o SumOrder B) (n : ℕ) :
    e (initial B n) = initial B n := by
  induction n with
  | zero => exact e.map_bot
  | succ n ih =>
    change e (Order.succ (initial B n)) = Order.succ (initial B n)
    rw [e.map_succ, ih]

/-- The induced permutation on the finite-interval blocks, in their quotient order. -/
def blockFactor (e : SumOrder B ≃o SumOrder B) : B ≃o B :=
  (blockOrderOfSum B).trans ((noninitialBlocksCongr e).trans (blockOrderOfSum B).symm)

private theorem blockOf_image (e : SumOrder B ≃o SumOrder B) (b : B) (z : ℤ) :
    blockOf (e (atBlock B b z)) = (blockOrderOfSum B (blockFactor B e b)).val := by
  rw [← blockOrderCongr_apply, blockOf_right]
  change (noninitialBlocksCongr e (blockOrderOfSum B b)).val =
    ((blockOrderOfSum B) ((blockOrderOfSum B).symm (noninitialBlocksCongr e (blockOrderOfSum B b)))).val
  rw [OrderIso.apply_symm_apply]

private def integerCoordinate (x : SumOrder B) : ℤ :=
  match ofLex x with
  | .inl _ => 0
  | .inr p => (ofLex p).2

private theorem image_atBlock (e : SumOrder B ≃o SumOrder B) (b : B) (z : ℤ) :
    e (atBlock B b z) =
      atBlock B (blockFactor B e b) (integerCoordinate B (e (atBlock B b z))) := by
  obtain ⟨y,hy⟩ := toLex.surjective (e (atBlock B b z))
  cases y with
  | inl n =>
    have h : e (initial B n) = e (atBlock B b z) := (fixes_initial B e n).trans hy
    have h' := congrArg ofLex (e.injective h)
    exact (Sum.inl_ne_inr h').elim
  | inr p =>
    obtain ⟨⟨c,w⟩,rfl⟩ := toLex.surjective p
    change atBlock B c w = e (atBlock B b z) at hy
    have h := (blockOf_image B e b z)
    rw [← hy, blockOf_right] at h
    have hc : c = blockFactor B e b := (blockOrderOfSum B).injective (Subtype.ext h)
    rw [← hy, ← hc]
    rfl

private def fiber (e : SumOrder B ≃o SumOrder B) (b : B) (z : ℤ) : ℤ :=
  integerCoordinate B (e (atBlock B b z))

private theorem fiber_succ (e : SumOrder B ≃o SumOrder B) (b : B) (z : ℤ) :
    fiber B e b (z+1) = fiber B e b z + 1 := by
  have h := e.map_succ (atBlock B b z)
  change e (atBlock B b (z+1)) = Order.succ (e (atBlock B b z)) at h
  rw [image_atBlock B e b z] at h
  exact congrArg (integerCoordinate B) h

/-- The restriction between two integer blocks is a translation. -/
theorem fiber_translation (e : SumOrder B ≃o SumOrder B) (b : B) (z : ℤ) :
    fiber B e b z = z + fiber B e b 0 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [fiber_succ, ih]
    omega
  | pred z ih =>
    have h := fiber_succ B e b (-(z : ℤ)-1)
    rw [sub_add_cancel, ih] at h
    omega

def extract (e : SumOrder B ≃o SumOrder B) : BlockProduct B :=
  ⟨Multiplicative.ofAdd (fun c => fiber B e ((blockFactor B e).symm c) 0), blockFactor B e⟩

private theorem assemble_extract (e : SumOrder B ≃o SumOrder B) :
    assemble B (extract B e) = e := by
  ext x
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl n => exact (fixes_initial B e n).symm
  | inr p =>
    obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective p
    change assemble B (extract B e) (atBlock B b z) = e (atBlock B b z)
    rw [assemble_atBlock, image_atBlock B e b z]
    change atBlock B (blockFactor B e b)
      (z + fiber B e ((blockFactor B e).symm (blockFactor B e b)) 0) =
      atBlock B (blockFactor B e b) (fiber B e b z)
    rw [OrderIso.symm_apply_apply, fiber_translation B e b z]

private theorem assemble_injective : Function.Injective (assemble B) := by
  intro p q h
  have hzero (b : B) : p.right b = q.right b ∧
      p.left.toAdd (p.right b) = q.left.toAdd (q.right b) := by
    have hz := congrArg (fun e : SumOrder B ≃o SumOrder B => e (atBlock B b 0)) h
    change assemble B p (atBlock B b 0) = assemble B q (atBlock B b 0) at hz
    rw [assemble_atBlock, assemble_atBlock, zero_add, zero_add] at hz
    exact (atBlock_eq_iff B).mp hz
  have hr : p.right = q.right := OrderIso.ext (funext fun b => (hzero b).1)
  have hs : p.left = q.left := by
    change p.left.toAdd = q.left.toAdd
    funext c
    have ht := (hzero (p.right.symm c)).2
    rwa [← hr, OrderIso.apply_symm_apply] at ht
  exact SemidirectProduct.ext hs hr

/-- The multiplicative decomposition for the split block order. -/
def splitMulEquiv : BlockProduct B ≃* (SumOrder B ≃o SumOrder B) :=
  { Equiv.ofBijective (assemble B)
      ⟨assemble_injective B, fun e => ⟨extract B e,assemble_extract B e⟩⟩ with
    map_mul' := fun p q => by
      ext x
      obtain ⟨x,rfl⟩ := toLex.surjective x
      cases x with
      | inl n => rfl
      | inr p' =>
        obtain ⟨⟨b,z⟩,rfl⟩ := toLex.surjective p'
        change assemble B (p*q) (atBlock B b z) = assemble B p (assemble B q (atBlock B b z))
        rw [assemble_atBlock, assemble_atBlock, assemble_atBlock, mul_order, mul_shift,
          OrderIso.symm_apply_apply]
        congr 1
        omega }

end
end YTheoryNIP.OrderBlockAutomorphisms
