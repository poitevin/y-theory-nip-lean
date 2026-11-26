import YTheoryNIP.IntrinsicFormula
import NormFormula.Combinatorics.FiniteIPPattern

/-! Fixed-gap patterns for formulas on two tuples of rational ball sorts. -/

namespace YTheoryNIP.NIPPatterns

open ContinuousLogic IntrinsicFormula

noncomputable section

variable {m k : ℕ} {Γ : Context language (m+k)}

abbrev Row (M : Prestructure language) (Γ : Context language (m+k)) :=
  M.Assignment (fun i : Fin m => Γ (i.castAdd k))

abbrev Parameter (M : Prestructure language) (Γ : Context language (m+k)) :=
  M.Assignment (fun j : Fin k => Γ (j.natAdd m))

def join {M : Prestructure language} (x : Row M Γ) (y : Parameter M Γ) : M.Assignment Γ :=
  Fin.addCases x y

@[simp] theorem join_left {M : Prestructure language}
    (x : Row M Γ) (y : Parameter M Γ) (i : Fin m) :
    join x y (i.castAdd k) = x i := Fin.addCases_left i

@[simp] theorem join_right {M : Prestructure language}
    (x : Row M Γ) (y : Parameter M Γ) (i : Fin k) :
    join x y (i.natAdd m) = y i := Fin.addCases_right i

def value (M : Prestructure language) (φ : Formula language Γ) (x : Row M Γ) (y : Parameter M Γ) : ℝ :=
  φ.realize M (join x y)

/-- A single parameter realizes the high threshold on the subset and the
low threshold on its complement. -/
def Determines {n : ℕ} {P : Type*} (v : Fin n → P → ℝ)
    (r s : ℝ) (b : P) (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, s ≤ v i b) ∧ ∀ i ∉ S, v i b ≤ r

def determined {n : ℕ} {P : Type*} (v : Fin n → P → ℝ) (r s : ℝ) : Finset (Finset (Fin n)) :=
  by classical exact Finset.univ.filter (fun S => ∃ b, Determines v r s b S)

theorem mem_determined {n : ℕ} {P : Type*} {v : Fin n → P → ℝ} {r s : ℝ} {S : Finset (Fin n)} :
    S ∈ determined v r s ↔ ∃ b, Determines v r s b S := by
  simp [determined]

/-- A code that controls every evaluation to within the threshold gap
bounds the number of determined subsets by its cardinality. -/
theorem card_determined_le_of_code {n : ℕ} {P C : Type*} [Fintype C]
    (v : Fin n → P → ℝ) {r s : ℝ} (code : P → C)
    (hcode : ∀ b b', code b = code b' → ∀ i, |v i b-v i b'| < s-r) :
    (determined v r s).card ≤ Fintype.card C := by
  classical
  have hw (S : determined v r s) : ∃ b, Determines v r s b S.val :=
    mem_determined.mp S.property
  choose b hb using hw
  have hinj : Function.Injective (code ∘ b) := by
    intro S T he
    apply Subtype.ext
    ext i
    have h := abs_lt.mp (hcode (b S) (b T) he i)
    constructor
    · intro hi
      by_contra hj
      linarith [(hb S).1 i hi,(hb T).2 i hj]
    · intro hj
      by_contra hi
      linarith [(hb S).2 i hi,(hb T).1 i hj]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective (code ∘ b) hinj

end
end YTheoryNIP.NIPPatterns
