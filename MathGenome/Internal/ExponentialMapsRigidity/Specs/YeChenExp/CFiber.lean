import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section

open Set
open scoped ENNReal

namespace Specs.YeChenExp.CFiber

open Green (planeGreen planeGreenExtended)
open Geometry (PlaneHolomorphicCover)

/-- The Green kernel downstairs is the sum over the entire fiber, including at a pole. -/
def green_fiber_sum_type : Prop :=
  ∀ {U V : Set ℂ} {F : ℂ → ℂ},
    IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
    IsOpen V → IsSimplyConnected V → V ≠ univ →
    PlaneHolomorphicCover V (U \ {0}) F →
    ∀ {x y : ℂ}, x ∈ V → y ∈ V →
      planeGreenExtended U (F x) (F y) =
        ∑' z : {z : ℂ // z ∈ V ∧ F z = F y}, planeGreenExtended V x z

/-- Uniform loss when one specified lift is singled out, with the same constant
also giving the lower bound for two arbitrary points of the punctured target. -/
def green_fiber_lower_type : Prop :=
  ∀ M : ℝ, ∃ c : ℝ, 0 < c ∧
    (∀ {U V : Set ℂ} {F : ℂ → ℂ},
      IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
      IsOpen V → IsSimplyConnected V → V ≠ univ →
      PlaneHolomorphicCover V (U \ {0}) F →
      ∀ {x y : ℂ}, x ∈ V → y ∈ V →
        let u := planeGreen U 0 (F x)
        let v := planeGreen U 0 (F y)
        u ≤ M →
          planeGreenExtended V x y + ENNReal.ofReal (c * u * min v 1) ≤
            planeGreenExtended U (F x) (F y)) ∧
    (∀ {U : Set ℂ},
      IsOpen U → IsSimplyConnected U → U ≠ univ → 0 ∈ U →
      ∀ {a b : ℂ}, a ∈ U \ {0} → b ∈ U \ {0} →
        let u := planeGreen U 0 a
        let v := planeGreen U 0 b
        u ≤ M →
          ENNReal.ofReal (c * u * min v 1) ≤ planeGreenExtended U a b)

end Specs.YeChenExp.CFiber
