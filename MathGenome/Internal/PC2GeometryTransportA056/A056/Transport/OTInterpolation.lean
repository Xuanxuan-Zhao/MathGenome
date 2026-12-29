import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation

noncomputable section
namespace A056.OT.Interpolation

variable {d : ℕ} {p : ℝ} {hp : 1 ≤ p}

abbrev interpolatePoint := @A056.OT.interpolatePoint d

abbrev interpolationLaw := @A056.OT.interpolationLaw d

abbrev IsDisplacementInterpolation := @A056.OT.IsDisplacementInterpolation d p hp

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

abbrev IsWpGeodesicFrom {p : ℝ} {hp : 1 ≤ p} := @A056.OT.IsWpGeodesicFrom X _ _ p hp

abbrev KConvexAlong := @A056.OT.KConvexAlong X _ _

end A056.OT.Interpolation
