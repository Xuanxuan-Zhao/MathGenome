import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH

universe u v w

namespace Geo05

/-- A sequence of nonempty compact metric spaces converges in Gromov–Hausdorff distance
when its distances to the limit space tend to zero. -/
abbrev CompactGHConverges := @Specs.Geo05.CompactGHConverges.{u, v}

/-- The sequence and its limit embed isometrically into one compact metric space, with
Hausdorff convergence of the embedded ranges. -/
abbrev HasCommonCompactRealization :=
  @Specs.Geo05.HasCommonCompactRealization.{u, v, w}

end Geo05
