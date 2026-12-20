import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.C0518
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SurfaceRegionsEuler

namespace Geo0702.Surface.C0518

universe u

/-- The planar region decomposition and Euler identity for a compact smooth surface. -/
theorem surfaceRegionsEuler : Specs.Geo0702.Surface.C0518.SurfaceRegionsEuler.{u} := by
  intro kind M _ _ S
  exact P202.SurfaceRegionsEuler.surfaceRegionsEuler S

end Geo0702.Surface.C0518
