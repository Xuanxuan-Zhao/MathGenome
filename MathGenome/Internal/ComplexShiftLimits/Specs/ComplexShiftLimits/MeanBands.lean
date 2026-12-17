import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Mertens
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Filter Finset
open scoped Topology ContDiff

namespace ComplexShiftLimits.MeanBandsSpec

noncomputable section

/-- The primes in the half-open band `(N^a, N^b]`. -/
def primeBand (N : ℕ) (a b : ℝ) : Finset ℕ :=
  LocalUniformity.primesUpTo ((N : ℝ) ^ b) \ LocalUniformity.primesUpTo ((N : ℝ) ^ a)

/-- Reciprocal mass of the band. -/
def bandMass (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ primeBand N a b, 1 / (p : ℝ)

/-- With the indicated support of `W`, all terms for positive `l > N` vanish. -/
def bandSum (W : ℝ → ℝ) (v : ShiftSpec.Phase) (N : ℕ) (a b c : ℝ) : ℂ :=
  ∑ p ∈ primeBand N a b, ∑ q ∈ primeBand N b c, ∑ l ∈ Icc 1 N,
    (v p : ℂ) * (v q : ℂ) * (v l : ℂ) * (W ((p : ℝ) * q * l / N) : ℂ)

def bandMassTendstoStatement : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    Tendsto (fun N : ℕ => bandMass N a b) atTop (𝓝 (Real.log (b / a)))

def meanBandsStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ (W : ℝ → ℝ) (ε a b c : ℝ) (N₀ : ℕ),
      ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      tsupport W ⊆ Set.Ioo 0 1 ∧ (∀ x, 0 ≤ W x ∧ W x ≤ 1) ∧
      0 < ε ∧ 2 * ε < δ / 8 ∧ Set.EqOn W 1 (Set.Icc ε (1 - ε)) ∧
      0 < a ∧ a < b ∧ b < c ∧ c < 1 / 4 ∧ 0 < N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → 0 < bandMass N a b ∧ 0 < bandMass N b c ∧
        ∀ v : ShiftSpec.Phase,
          δ * (N : ℝ) ≤ ‖∑ n ∈ Icc 1 N, (v n : ℂ)‖ →
          δ * bandMass N a b * bandMass N b c * (N : ℝ) / 2 ≤
            ‖bandSum W v N a b c‖

end
end ComplexShiftLimits.MeanBandsSpec
