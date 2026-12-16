import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLogBridge

namespace ShiftLimits.Coding.LogBridgeSpec

open OrdinaryV89 OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
open OrdinaryV89.AffineLogBridgeSpec

/-- The weighted window converges along the realizing sequence and is bounded by
the logarithm times the upper limit over all lower cutoffs. -/
def logWindowStatement : Prop := OrdinaryV89.AffineLogBridgeSpec.logWindowStatement

/-- The sum of dyadic prefix expectations is bounded by the raw window integral
with coefficient two, plus one for the contribution below the window. -/
def dyadicSumStatement : Prop := OrdinaryV89.AffineLogBridgeSpec.dyadicSumStatement

/-- A nonzero correlation forces a positive logarithmic lower limit at order
`k`, with the same constant at every positive word length. -/
def criterionLowerBoundStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (M : Model v) (N : ℕ → ℝ), Realizes M N →
    ∀ (d : CorrelationData k) (γ : ℂ), correlation M d = γ → γ ≠ 0 →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℕ, 1 ≤ m →
        c₀ / (2 * Real.log 2) ≤ u k m (v.seq (first v))

end ShiftLimits.Coding.LogBridgeSpec
