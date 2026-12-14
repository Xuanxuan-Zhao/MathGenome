import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NormFiber
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

namespace LocalUniformity.ShiftSeriesSpec

open Polynomial
open scoped BigOperators

noncomputable section

variable {p v : ℕ} [Fact p.Prime]

/-- `true` represents the sign +1 and `false` represents the sign −1.
The inverse character takes the value zero at zero. -/
def eta (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) (F : (ZMod p)[X]) : ℂ :=
  ∏ i, (if positive i then χ else χ⁻¹) (F.eval (a i))

/-- All monic polynomials of a given degree over the prime field. -/
def monicPolynomials (p : ℕ) [Fact p.Prime] (d : ℕ) : Finset (ZMod p)[X] := by
  classical
  let S := {F : (ZMod p)[X] | F.Monic ∧ F.natDegree = d}
  let f (F : S) (i : Fin (d + 1)) := F.val.coeff i
  have hf : Function.Injective f := by
    intro F G h
    apply Subtype.ext
    ext i
    by_cases hi : i < d + 1
    · exact congrFun h ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [G.property.2]
        omega
      · rw [F.property.2]
        omega
  letI : Fintype S := Fintype.ofInjective f hf
  exact (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩

def degreeSum (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) (d : ℕ) : ℂ :=
  ∑ F ∈ monicPolynomials p d, eta χ a positive F

/-- The series obtained by summing over all monic polynomials by degree. -/
def series (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) : PowerSeries ℂ :=
  PowerSeries.mk (degreeSum χ a positive)

/-- The polynomial representing the series under the distinctness and
nonprincipality hypotheses. -/
def L (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) : ℂ[X] :=
  ∑ d ∈ Finset.range v, monomial d (degreeSum χ a positive d)

/-- The coefficient of degree `n` in the formal logarithmic derivative
multiplied by the series variable. -/
def logCoeff (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) (n : ℕ) : ℂ :=
  let S := series χ a positive
  PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative S * S⁻¹)

def shiftProduct (a : Fin v → ZMod p) (positive : Fin v → Bool) : (ZMod p)[X] :=
  ∏ i ∈ Finset.univ.filter (fun i => positive i), (C (a i) - X)

def normSum (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) (n : ℕ) : ℂ :=
  let A := shiftProduct a positive
  let B := shiftProduct a (fun i => !positive i)
  ∑ x ∈ NormFiberSpec.regularPoints (n := n) A B,
    χ (Algebra.norm (ZMod p) (aeval x A / aeval x B))

def irreducibleSum (χ : DirichletCharacter ℂ p) (a : Fin v → ZMod p)
    (positive : Fin v → Bool) (n : ℕ) : ℂ := by
  classical
  exact ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n),
    ∑ P ∈ (monicPolynomials p d).filter Irreducible,
      (d : ℂ) * eta χ a positive P ^ (n / d)

def etaType := ∀ (p v : ℕ) [Fact p.Prime], DirichletCharacter ℂ p →
  (Fin v → ZMod p) → (Fin v → Bool) → (ZMod p)[X] → ℂ

def seriesType := ∀ (p v : ℕ) [Fact p.Prime], DirichletCharacter ℂ p →
  (Fin v → ZMod p) → (Fin v → Bool) → PowerSeries ℂ

def polynomialType := ∀ (p v : ℕ) [Fact p.Prime], DirichletCharacter ℂ p →
  (Fin v → ZMod p) → (Fin v → Bool) → ℂ[X]

def coefficientType := ∀ (p v : ℕ) [Fact p.Prime], DirichletCharacter ℂ p →
  (Fin v → ZMod p) → (Fin v → Bool) → ℕ → ℂ

def polynomialStatement : Prop :=
  ∀ (p v : ℕ) [Fact p.Prime], 0 < v → ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
    ∀ (a : Fin v → ZMod p), Function.Injective a → ∀ positive : Fin v → Bool,
      (L χ a positive : PowerSeries ℂ) = series χ a positive ∧
        (L χ a positive).natDegree ≤ v - 1 ∧ (L χ a positive).eval 0 = 1

def eulerCoefficientStatement : Prop :=
  ∀ (p v : ℕ) [Fact p.Prime], 0 < v → ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
    ∀ (a : Fin v → ZMod p), Function.Injective a → ∀ (positive : Fin v → Bool)
      (n : ℕ), 0 < n → logCoeff χ a positive n = irreducibleSum χ a positive n

def normCoefficientStatement : Prop :=
  ∀ (p v : ℕ) [Fact p.Prime], 0 < v → ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
    ∀ (a : Fin v → ZMod p), Function.Injective a → ∀ (positive : Fin v → Bool)
      (n : ℕ), 0 < n → logCoeff χ a positive n = normSum χ a positive n

def coefficientBoundStatement : Prop :=
  ∀ (p v : ℕ) [Fact p.Prime], 0 < v → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
      ∀ (a : Fin v → ZMod p), Function.Injective a → ∀ (positive : Fin v → Bool)
        (n : ℕ), 0 < n → ‖logCoeff χ a positive n‖ ≤ C * Real.sqrt (p ^ n : ℕ)

def zeroFreeStatement : Prop :=
  ∀ (p v : ℕ) [Fact p.Prime], 0 < v → ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
    ∀ (a : Fin v → ZMod p), Function.Injective a → ∀ (positive : Fin v → Bool)
      (z : ℂ), ‖z‖ < (Real.sqrt p)⁻¹ → (L χ a positive).eval z ≠ 0

end

end LocalUniformity.ShiftSeriesSpec
