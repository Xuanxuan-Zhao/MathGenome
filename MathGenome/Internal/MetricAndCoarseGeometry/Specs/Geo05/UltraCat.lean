import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

namespace Geo05.UltraCatSpec

universe u

/-- A free metric ultralimit of pointed CAT(0) spaces is CAT(0). -/
def ultralimitCatZero : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (o : ∀ i, X i)
    (ω : Ultrafilter ℕ), FreeUltrafilter ω →
    (∀ i, ComparisonSpec.cat 0 (X i)) →
    letI := UltralimitSpec.ultralimitMetricValue ω X o
    ComparisonSpec.cat 0 (UltralimitSpec.ultralimitValue ω X o)

end Geo05.UltraCatSpec
