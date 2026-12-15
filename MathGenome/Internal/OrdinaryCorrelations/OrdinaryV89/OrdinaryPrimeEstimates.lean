import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryPrimeEstimates
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortRow

namespace OrdinaryV89.OrdinaryPrimeEstimates

/-- Ordinary prime estimates, including the Mangoldt bound for the closed short row. -/
theorem ordinaryPrimeEstimates : OrdinaryPrimeEstimatesSpec.ordinaryPrimeEstimatesStatement :=
  ⟨PrimeCounts.psiBound, PrimeCounts.reciprocalMertens, PrimeCounts.primeProduct,
    PrimeCounts.dyadicPrimes, ShortRow.shortRow⟩

end OrdinaryV89.OrdinaryPrimeEstimates
