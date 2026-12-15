import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels

set_option autoImplicit false

open Set

namespace Specs.Geo05.KSideContinuity

open Specs.Geo05.KModels

/-- At fixed curvature, the distance across two sides is jointly continuous
in all three admissible lengths and both side fractions. -/
def continuousOnSidePointDistanceType : Prop :=
  ∀ k : ℝ,
    ContinuousOn
      (fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
        sidePointDistanceValue k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      {x | admissibleLengthsValue k x.1 x.2.1 x.2.2.1 ∧
        x.2.2.2.1 ∈ Icc 0 1 ∧ x.2.2.2.2 ∈ Icc 0 1}

/-- The error in replacing the distance by either radius is at most the other radius. -/
def sidePointDistanceRadiusBoundsType : Prop :=
  ∀ {k a b c u v : ℝ}, admissibleLengthsValue k a b c →
    u ∈ Icc 0 1 → v ∈ Icc 0 1 →
    |sidePointDistanceValue k a b c u v - v * b| ≤ u * a ∧
    |sidePointDistanceValue k a b c u v - u * a| ≤ v * b

/-- The distance between two points on one side is jointly continuous
in the length and fractions. -/
def continuousSameSideDistanceType : Prop :=
  Continuous (fun x : ℝ × ℝ × ℝ => sameSideDistanceValue x.1 x.2.1 x.2.2)

end Specs.Geo05.KSideContinuity
