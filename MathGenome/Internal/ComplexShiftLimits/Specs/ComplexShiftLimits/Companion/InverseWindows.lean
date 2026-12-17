import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WindowIntegral

open Filter
open OrdinaryV89 (ArithmeticSequence OneBounded)
open scoped Topology

namespace ComplexShiftLimits.Companion.InverseWindowsSpec

/-- Diagonalize the positive fixed-window limits and find a dyadic interval
with a positive mean at the selected cutoff. The window at index `n` has
length `n + 1`. The dyadic interval and its index bounds are eventual. -/
def selectStatement : Prop :=
  ∀ (s : ℕ) (N : ℕ → ℕ) (v : ℕ → ArithmeticSequence)
    (B : ℕ → ℕ) (L : ℕ → ℝ) (c : ℝ),
    2 ≤ s →
    (∀ j, 0 < N j) →
    Tendsto N atTop atTop →
    (∀ j, OneBounded (v j)) →
    0 < c →
    (∀ m, 0 < m → 64 ≤ B m ∧ ∃ e : ℕ, B m = 2 ^ e) →
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ m : ℕ in atTop, a * (m : ℝ) ≤ (B m : ℝ) ∧
        (B m : ℝ) ≤ b * (m : ℝ)) →
    (∀ m, 0 < m → c / 2 ≤ L m ∧
      Tendsto (fun j => ArrayDataSpec.windowAverage s m (B m) (N j) (v j))
        atTop (𝓝 (L m))) →
    ∃ (σ X : ℕ → ℕ) (a' b' : ℝ) (r₀ : ℕ),
      StrictMono σ ∧ 0 < a' ∧ 0 < b' ∧ (2 : ℝ)⁻¹ ^ r₀ < c / 8 ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ Real.log (N (σ n)) ∧
        c / 4 ≤ ArrayDataSpec.windowAverage s (n + 1) (B (n + 1)) (N (σ n)) (v (σ n))) ∧
      ∀ᶠ n : ℕ in atTop,
        N (σ n) ≤ X n ∧ n + 1 ≤ X n ∧
        a' * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ) ≤ (X n : ℝ) ∧
        (X n : ℝ) ≤ b' * ((n + 1 : ℕ) : ℝ) * (N (σ n) : ℝ) ∧
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ r₀ ∧ 4 * B (n + 1) * N (σ n) = 2 ^ r * X n) ∧
        c / 8 ≤ AnalyticDataSpec.meanLocalGowers s (v (σ n)) (X n) (n + 1 : ℕ)

end ComplexShiftLimits.Companion.InverseWindowsSpec
