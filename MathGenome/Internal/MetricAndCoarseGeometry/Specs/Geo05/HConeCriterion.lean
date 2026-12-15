import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

open Filter

namespace Geo05.HConeCriterionSpec

universe u

/-- D02.04. A nonempty geodesic metric space is hyperbolic exactly when every
asymptotic cone formed with a free ultrafilter, divergent positive scales,
and arbitrary basepoints is a real tree. -/
def hyperbolic_iff_all_cones_realTree : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], SegmentSpec.Geodesic X →
    (HSlimSpec.Hyperbolic X ↔
      ∀ (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (o : ℕ → X) (r : ℕ → ℝ)
        (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
        letI := ConeSpec.metricValue ω X o r hω hr hrInf
        TreeSpec.IsRealTree (ConeSpec.coneValue ω X o r hω hr hrInf))

end Geo05.HConeCriterionSpec
