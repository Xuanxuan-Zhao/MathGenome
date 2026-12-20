import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PlanarRegionEuler

/-! Shared planar-region definitions for the Gauss–Bonnet section. -/

noncomputable section

namespace Geo0702.Surface.PlaneRegions

abbrev Plane := P202Specs.PlanarRegionTopology.Plane
abbrev ParameterCircle := P202Specs.PlanarRegionTopology.ParameterCircle
abbrev RegularJordanCurve := P202Specs.PlanarRegionTopology.RegularJordanCurve
abbrev RegularJordanCurve.trace := P202Specs.PlanarRegionTopology.RegularJordanCurve.trace
abbrev LocallyOneSided := P202Specs.PlanarRegionTopology.LocallyOneSided
abbrev PlanarRegion := P202Specs.PlanarRegionTopology.PlanarRegion
abbrev PlanarRegion.carrier := P202Specs.PlanarRegionTopology.PlanarRegion.carrier
abbrev PlanarRegion.boundary := P202Specs.PlanarRegionTopology.PlanarRegion.boundary
abbrev IsInducedBoundaryOrientation := P202Specs.PlanarRegionTopology.IsInducedBoundaryOrientation
abbrev topologicalEuler := @P202Specs.EulerPoincare.topologicalEuler

end Geo0702.Surface.PlaneRegions
