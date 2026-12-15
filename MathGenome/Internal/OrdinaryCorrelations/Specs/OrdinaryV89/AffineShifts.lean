import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLogBridge

open Filter
open scoped Topology

namespace OrdinaryV89.AffineShiftsSpec

open AffineRecords

/-- The ordinary full-prefix correlation for arbitrary distinct signed shifts,
under the order-`k` logarithmic window test on the first factor. -/
def shiftsStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k), C_s k (v.seq (AffineLogBridgeSpec.first v)) →
    ∀ (h : Fin k → ℤ), Function.Injective h →
    ∀ (ψ : ArithmeticSequence), OneBounded ψ →
    ∀ (d : ℕ+), (∀ n : ℕ, 0 < n → ψ (n + d) = ψ n) →
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
        ψ n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j))) atTop (𝓝 0)

end OrdinaryV89.AffineShiftsSpec
