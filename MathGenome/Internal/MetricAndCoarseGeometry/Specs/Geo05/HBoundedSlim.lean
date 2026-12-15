import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction
import Mathlib.Topology.Order.Basic

/-! Boundedness of the perimeter slimness function under sublinear growth (D02.04). -/

namespace Geo05.HBoundedSlimSpec

open Filter Set SegmentSpec HSlimFunctionSpec
open scoped Topology

universe u

/-- Sublinear perimeter slimness on a nonempty geodesic metric space is bounded
over all nonnegative perimeter bounds. -/
def bddAbove_slimnessFunction_of_tendsto_div : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], Geodesic X →
    Tendsto (fun t : ℝ => slimnessFunction X t / t) atTop (𝓝 0) →
    BddAbove (slimnessFunction X '' Ici 0)

end Geo05.HBoundedSlimSpec
