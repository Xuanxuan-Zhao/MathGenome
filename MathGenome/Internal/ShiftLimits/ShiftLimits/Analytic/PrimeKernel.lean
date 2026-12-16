import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.PrimeKernel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalizedPrimes

namespace ShiftLimits.Analytic.PrimeKernel

/-- The localized estimate for the character induced from the given primitive character. -/
theorem localized_prime_sums : Spec.localizedPrimeSums := by
  intro Φ hsmooth hcompact hsupport J hJ
  exact OrdinaryV89.LocalizedPrimes.localized_prime_bound
    Φ ⟨hsmooth, hcompact, hsupport⟩ J hJ

end ShiftLimits.Analytic.PrimeKernel
