import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReverse
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

namespace OrdinaryV89.AffineLocalTransferSpec

open AffineConvolutionsSpec (unitPhase)

/-- Section 21: the local test at a fixed order passes to the normalized prime phases
when the prime modulus deficits are summable with weight `1/p`. -/
def affineLocalTransferStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    Summable (fun p : Nat.Primes ↦ (1 - ‖b p.val‖) / (p.val : ℝ)) →
    C_s s b → C_s s (unitPhase b)

end OrdinaryV89.AffineLocalTransferSpec
