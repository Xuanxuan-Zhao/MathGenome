import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

noncomputable section

open Set Metric

namespace YeChenII.RtPropagateSpec

open DiskSpec (sphereFinite)
open RtCylDataSpec (CylinderReturn CylinderData CylinderGraph FixedCylinderWindows
  CylinderStopLongReturnBound CylinderEarlierReturnMargin)
open IsolationSpec (IsolatedUpTo)

/-- No positive proper iterate takes a point of the indicated physical disk
to another point of that disk. -/
def NoShortReturn (r : CylinderReturn) (C : CylinderData) (y δ : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → a < r.h → ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ,
    r.iterate a (C.chart r y u) ≠ sphereFinite (C.chart r y v)

/-- Propagation from the initial earlier-displacement bound, with uniform
tolerances for the scale ratio, translation error, and window errors. The
height quantifiers include finite endpoints. -/
def propagateShortReturns_type : Prop :=
  ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ (r : CylinderReturn) (C : CylinderData),
      CylinderGraph r C →
      FixedCylinderWindows r C ε →
      RtTwoSpec.EarlierReturnDisplacement r.affineMap.map.val r.h r.k r.p →
      (∀ y ∈ C.heights.withEnds,
        ‖C.step r y‖ ≤ ε * r.radius (C.center y) ∧
        (∀ u ∈ closedBall (0 : ℂ) 4,
          r.iterate r.k (C.chart r y u) ∈ DiskSpec.finiteChart.source ∧
          ‖C.inverseChart r y (r.finiteIterate r.k (C.chart r y u)) - (u + 1)‖ ≤ ε)) →
      (∀ y ∈ C.heights.withEnds, NoShortReturn r C y δ) ∧
      CylinderEarlierReturnMargin r C δ ∧
      (0 < C.τ → C.τ ≤ δ / 3 →
        (∀ y ∈ C.heights.withEnds, CylinderStopLongReturnBound r C.τ (C.center y)) →
        ∀ y ∈ C.heights.withEnds,
          IsolatedUpTo r.affineMap.map.val r.h
            ((sphereFinite ∘ C.chart r y) '' ball (0 : ℂ) (δ / 3)))

end YeChenII.RtPropagateSpec
