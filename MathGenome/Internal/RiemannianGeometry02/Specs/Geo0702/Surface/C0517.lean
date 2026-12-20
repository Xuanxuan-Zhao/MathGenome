import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PlaneTurning

namespace Geo0702.Surface.C0517.Spec

/-- C05.17 in Euclidean coordinates, with an arbitrary plane orientation.
The bounded side lies on the left. For every smooth arc presentation and
every continuous tangent-angle choice, the arc changes plus the shorter
signed corner angles sum to 2π forward and to −2π for every
reversed choice. The statement also gives the existence of presentations,
angle choices and tangent circuits, together with the circuit lift formula. -/
def boundaryTurningType : Prop :=
  P202Specs.PlaneTurning.Expected.boundaryTurning

end Geo0702.Surface.C0517.Spec
