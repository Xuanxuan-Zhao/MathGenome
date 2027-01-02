import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles

noncomputable section

/- The shared constructions live in the independent interface so other
chapters can use the very same fibers and local charts. -/
namespace IndexGeometry.TOP05.Bundles

abbrev PlaneBundle.{u} := @IndexGeometry.TOP05.PlaneBundle.{u}
abbrev Fiber.{u} := @IndexGeometry.TOP05.PlaneBundle.Fiber.{u}
abbrev Total.{u} := @IndexGeometry.TOP05.PlaneBundle.Total.{u}
abbrev proj.{u} := @IndexGeometry.TOP05.PlaneBundle.proj.{u}
abbrev point.{u} := @IndexGeometry.TOP05.PlaneBundle.point.{u}
abbrev vector.{u} := @IndexGeometry.TOP05.PlaneBundle.vector.{u}
abbrev MapOver.{u,v} := @IndexGeometry.TOP05.PlaneBundle.MapOver.{u,v}
abbrev Hom.{u} := @IndexGeometry.TOP05.PlaneBundle.Hom.{u}
abbrev Iso.{u} := @IndexGeometry.TOP05.PlaneBundle.Iso.{u}
abbrev Metric.{u} := @IndexGeometry.TOP05.PlaneBundle.Metric.{u}
abbrev inner.{u} := @IndexGeometry.TOP05.PlaneBundle.inner.{u}
abbrev FrameOrientation.{u} := @IndexGeometry.TOP05.PlaneBundle.FrameOrientation.{u}
abbrev Orientation.{u} := @IndexGeometry.TOP05.PlaneBundle.Orientation.{u}
abbrev trivial.{u} := @IndexGeometry.TOP05.PlaneBundle.trivial.{u}
abbrev pullback.{u,v} := @IndexGeometry.TOP05.PlaneBundle.pullback.{u,v}
abbrev underlyingReal.{u} := @IndexGeometry.TOP05.PlaneBundle.underlyingReal.{u}
abbrev dual.{u} := @IndexGeometry.TOP05.PlaneBundle.dual.{u}
abbrev sum.{u} := @IndexGeometry.TOP05.PlaneBundle.sum.{u}
abbrev tensor.{u} := @IndexGeometry.TOP05.PlaneBundle.tensor.{u}
abbrev exteriorDual.{u} := @IndexGeometry.TOP05.PlaneBundle.exteriorDual.{u}
abbrev exterior.{u} := @IndexGeometry.TOP05.PlaneBundle.exterior.{u}
abbrev tensorEquiv.{u} := @IndexGeometry.TOP05.PlaneBundle.tensorEquiv.{u}
abbrev exteriorEquiv.{u} := @IndexGeometry.TOP05.PlaneBundle.exteriorEquiv.{u}

end IndexGeometry.TOP05.Bundles
