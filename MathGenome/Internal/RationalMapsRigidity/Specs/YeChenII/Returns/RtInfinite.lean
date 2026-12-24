import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtConstant

open Filter Set Metric
open scoped Topology

namespace YeChenII.RtInfiniteSpec

open DiskSpec (HolomorphicOn sphereFinite finiteChart)
open RtCylDataSpec

/-- Closure in the physical plane of the union of the closed radius-four windows. -/
def windowClosure (C : CylinderData) : Set ℂ :=
  closure (⋃ y ∈ C.heights.withEnds, C.W '' closedBall (C.graph y) 4)

/-- The weak stopping bounds at the heights of the graph, including finite
endpoints. The small constants are fixed-index versions of the late-index
bounds. -/
def windowClosureStopBounds (r : CylinderReturn) (C : CylinderData) : Prop :=
  0 < C.τ ∧ 2 * C.τ < 1 / 50 ∧
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
    ∀ y ∈ C.heights.withEnds,
      C.step r y ≠ 0 ∧ ‖C.step r y‖ ≤ α * r.radius (C.center y) ∧
      CylinderStopLongReturnBound r C.τ (C.center y)

def cylinderWindowClosure_type : Prop :=
  ∀ (r : CylinderReturn) (C : CylinderData),
    windowClosureStopBounds r C →
    CylinderWindowValueBound r C 8 (1 / 2) →
    IsCompact (windowClosure C) ∧
    (∀ z ∈ windowClosure C, r.iterate r.h z ∈ finiteChart.source ∧
      ‖deriv (r.finiteIterate r.h) z - 1‖ < 1 / 2) ∧
    ∀ a < r.h, ∃ (U : Set ℂ), windowClosure C ⊆ U ∧
      HolomorphicOn U (r.finiteIterate a) ∧
      ∀ z ∈ U, r.iterate a z = sphereFinite (r.finiteIterate a z)

def cylinderInfiniteEndLimits_type : Prop :=
  ∀ (r : CylinderReturn) (C : CylinderData),
    windowClosureStopBounds r C →
    CylinderGraph r C →
    CylinderWindowsOn C 8 →
    CylinderWindowValueBound r C 8 (1 / 2) →
    CylinderWindowDerivativeBound r C 8 (1 / 2) →
    (∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ 1 / 10) →
    CylinderLiftOnStrip C →
    CylinderLiftEquations r C →
    (∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
    ∀ s : CylinderEnd, C.heights.infinite s →
      Tendsto (C.step r) (C.heights.atInfiniteEnd s) (𝓝 0) ∧
      ∃ p : ℂ, Tendsto C.center (C.heights.atInfiniteEnd s) (𝓝 p) ∧
        r.iterate r.h p = sphereFinite p ∧ r.iterate r.k p = sphereFinite p

end YeChenII.RtInfiniteSpec
