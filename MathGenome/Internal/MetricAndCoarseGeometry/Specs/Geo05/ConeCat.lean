import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

open Filter

namespace Geo05.ConeCatSpec

universe u

/-- Dividing the metric by a positive real preserves CAT(0). -/
def scaledCatZero : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} (hr : 0 < r),
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 (Scaled X r hr)

/-- The asymptotic cone of a CAT(0) space at any moving basepoints is CAT(0). -/
def coneCatZero : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : ℕ → X) (r : ℕ → ℝ)
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop),
    ComparisonSpec.cat 0 X →
    letI := ConeSpec.metricValue ω X o r hω hr hrInf
    ComparisonSpec.cat 0 (ConeSpec.coneValue ω X o r hω hr hrInf)

end Geo05.ConeCatSpec
