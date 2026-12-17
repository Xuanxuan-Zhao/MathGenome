import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Specs.ArithmeticShiftLaws.BandIntegral

/-- The prime Dirichlet sum with the negative sign in angular frequency. -/
def bandSum (B : Finset ℕ) (z : ℕ → ℂ) (v : ℝ) : ℂ :=
  ∑ p ∈ B, z p * Complex.exp (-(Complex.I * v * (Real.log (p : ℝ) : ℂ))) / (p : ℂ)

def bandSumType := Finset ℕ → (ℕ → ℂ) → ℝ → ℂ

/-- A finite subset of primes in the half-open band `(N^a, N^α]`. -/
def InBand (a α N : ℝ) (B : Finset ℕ) : Prop :=
  B ⊆ LocalUniformity.primesUpTo (N ^ α) \ LocalUniformity.primesUpTo (N ^ a)

def unitIntervalEstimate : Prop :=
  ∀ a α : ℝ, 0 < a → a < α →
    ∃ C N₀ : ℝ, 0 < C ∧ 1 < N₀ ∧
      ∀ (N : ℝ), N₀ ≤ N →
        ∀ (B : Finset ℕ) (z : ℕ → ℂ), InBand a α N B →
          (∀ p ∈ B, ‖z p‖ = 1) → ∀ j : ℝ,
            (∫ v in j..j + 1, ‖bandSum B z v‖ ^ 2) ≤ C / Real.log N

def tailEstimate : Prop :=
  ∀ a α : ℝ, 0 < a → a < α →
    ∃ C N₀ : ℝ, 0 < C ∧ 1 < N₀ ∧
      ∀ (N : ℝ), N₀ ≤ N →
        ∀ (B : Finset ℕ) (z : ℕ → ℂ), InBand a α N B →
          (∀ p ∈ B, ‖z p‖ = 1) → ∀ T : ℝ, 0 ≤ T →
            IntegrableOn (fun v : ℝ ↦ ‖bandSum B z v‖ ^ 2 / (1 + v ^ 2))
              {v : ℝ | T < |v|} ∧
            (∫ v in {v : ℝ | T < |v|}, ‖bandSum B z v‖ ^ 2 / (1 + v ^ 2)) ≤
              C / ((1 + T) * Real.log N)

end Specs.ArithmeticShiftLaws.BandIntegral
