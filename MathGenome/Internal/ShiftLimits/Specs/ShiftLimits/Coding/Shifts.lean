import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs

open Filter OrdinaryV89
open scoped BigOperators Topology

namespace ShiftLimits.Coding.ShiftsSpec

/-- Ordinary cancellation for distinct signed shifts with a one-bounded periodic weight.
The order of the logarithmic window test is the number of factors. -/
def shiftsStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ArithmeticSequence),
    (∀ j, CompletelyMultiplicative (v j)) →
    (∀ j (n : ℕ), 0 < n → ‖v j n‖ = 1) →
    C_s k (v ⟨0, by omega⟩) →
    ∀ (h : Fin k → ℤ), Function.Injective h →
    ∀ (ψ : ArithmeticSequence), OneBounded ψ →
    ∀ (d : ℕ), 0 < d → (∀ n : ℕ, 0 < n → ψ (n + d) = ψ n) →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, ψ n * ∏ j, zeroExtend (v j) ((n : ℤ) + h j)) /
          (N : ℂ)) atTop (𝓝 0)

/-- The corresponding cancellation for positive-slope affine forms with pairwise
distinct intercept-to-slope ratios and any bounded periodic weight. -/
def unitFormsStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ArithmeticSequence),
    (∀ j, CompletelyMultiplicative (v j)) →
    (∀ j (n : ℕ), 0 < n → ‖v j n‖ = 1) →
    C_s k (v ⟨0, by omega⟩) →
    ∀ (L : Fin k → AffineForm), Function.Injective (fun j => (L j).ratio) →
    ∀ (ψ : ArithmeticSequence), BoundedPeriodic ψ →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, ψ n * affineProduct L v n) / (N : ℂ)) atTop (𝓝 0)

end ShiftLimits.Coding.ShiftsSpec
