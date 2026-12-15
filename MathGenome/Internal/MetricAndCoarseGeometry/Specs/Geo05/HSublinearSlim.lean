import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Trees

open Filter
open scoped Topology

namespace Geo05.HSublinearSlimSpec

universe u

/-- If every asymptotic cone is a real tree, the perimeter slimness function
grows sublinearly at infinity. -/
def tendsto_slimnessFunction_div_atTop_zero : Prop :=
  ∀ (X : Type u) [MetricSpace X] [Nonempty X], SegmentSpec.Geodesic X →
    (∀ (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (o : ℕ → X) (r : ℕ → ℝ)
      (hr : ∀ n, 0 < r n) (hrInf : Tendsto r atTop atTop),
      letI := ConeSpec.metricValue ω X o r hω hr hrInf
      TreeSpec.IsRealTree (ConeSpec.coneValue ω X o r hω hr hrInf)) →
    Tendsto (fun t : ℝ => HSlimFunctionSpec.slimnessFunction X t / t) atTop (𝓝 0)

end Geo05.HSublinearSlimSpec
