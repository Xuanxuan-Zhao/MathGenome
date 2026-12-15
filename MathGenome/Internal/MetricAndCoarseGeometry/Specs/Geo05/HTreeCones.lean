import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

open Filter

namespace Geo05.HTreeConesSpec

universe u

/-- The forward direction of D02.04 for arbitrary scales, basepoints and free ultrafilters. -/
def isRealTree_cone_of_hyperbolic : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X],
    HSlimSpec.Hyperbolic X →
    ∀ (o : ℕ → X) (r : ℕ → ℝ) (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
      (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
    letI := ConeSpec.metricValue ω X o r hω hr hrInf
    TreeSpec.IsRealTree (ConeSpec.coneValue ω X o r hω hr hrInf)

end Geo05.HTreeConesSpec
