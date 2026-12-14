import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The common-threshold patterns and exponential bound used in the proof of NIP. -/

namespace NormFormula

open Filter

/-- A finite independence pattern with common low and high thresholds.
Membership in `S` means a high value, and nonmembership means a low value. -/
def IsIPPattern {ρ β : Type*} [Fintype ρ]
    (value : ρ → β → ℝ) (low high : ℝ) : Prop :=
  ∀ S : Finset ρ, ∃ b : β,
    (∀ r ∈ S, high ≤ value r b) ∧
    (∀ r ∉ S, value r b ≤ low)

/-- For fixed natural constants `C` and `d`, `C(n+1)^d` is eventually
strictly smaller than `2^n`. -/
theorem eventually_polynomial_lt_two_pow (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d < 2 ^ n := by
  have hden : 0 < 2 * ((C : ℝ) + 1) := by positivity
  have hlimit := tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1 : ℝ) < 2)
  have hevent : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ d / 2 ^ m < (2 * ((C : ℝ) + 1))⁻¹ :=
    hlimit.eventually (gt_mem_nhds (inv_pos.mpr hden))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' := hN (n + 1) (hn.trans (Nat.le_succ n))
  have hpowpos : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hlt : ((n + 1 : ℕ) : ℝ) ^ d <
      (2 * ((C : ℝ) + 1))⁻¹ * (2 : ℝ) ^ (n + 1) :=
    (div_lt_iff₀ hpowpos).mp hn'
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  have hscale := mul_lt_mul_of_pos_left hlt (show 0 < (C : ℝ) + 1 by positivity)
  have hmain : (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d < (2 : ℝ) ^ n := by
    calc
      (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d ≤
          ((C : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) ^ d := by
        nlinarith
      _ < ((C : ℝ) + 1) *
          ((2 * ((C : ℝ) + 1))⁻¹ * (2 : ℝ) ^ (n + 1)) := hscale
      _ = (2 : ℝ) ^ n := by
        rw [pow_succ]
        field_simp
  exact_mod_cast hmain

/-- Pointwise form of exponential domination, convenient for bounding
shattered row counts. -/
theorem exists_polynomial_lt_two_pow_bound (C d : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → C * (n + 1) ^ d < 2 ^ n :=
  eventually_atTop.mp (eventually_polynomial_lt_two_pow C d)

end NormFormula
