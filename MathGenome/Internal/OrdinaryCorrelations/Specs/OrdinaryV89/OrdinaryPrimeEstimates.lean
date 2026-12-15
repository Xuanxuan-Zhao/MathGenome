import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortRow

namespace OrdinaryV89.OrdinaryPrimeEstimatesSpec

/-- Lemma 27.1. The prefix estimates hold at real cutoffs (x ≥ 2), the
dyadic count includes both endpoints, and the short row includes every positive
integer within distance (4y/T) of its real center. -/
def ordinaryPrimeEstimatesStatement : Prop :=
  PrimeCountsSpec.psiBoundStatement ∧
  PrimeCountsSpec.reciprocalMertensStatement ∧
  PrimeCountsSpec.primeProductStatement ∧
  PrimeCountsSpec.dyadicPrimesStatement ∧
  ShortRowSpec.shortRowStatement

end OrdinaryV89.OrdinaryPrimeEstimatesSpec
