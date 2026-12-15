import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

namespace Geo05.UltraCompleteSpec

universe u

/-- The zero-distance quotient of a pointed metric family along a free ultrafilter
is complete for its ultralimit metric. -/
def ultralimitComplete : Prop :=
  ∀ (ω : Ultrafilter ℕ) (_ : FreeUltrafilter ω)
    (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (o : ∀ i, X i),
    letI := UltralimitSpec.ultralimitMetricValue ω X o
    CompleteSpace (UltralimitSpec.ultralimitValue ω X o)

end Geo05.UltraCompleteSpec
