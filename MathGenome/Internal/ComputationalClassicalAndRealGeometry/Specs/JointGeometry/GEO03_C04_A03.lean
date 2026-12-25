import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Space
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry.DesarguesInSpaceSpec

universe u v w

/-- In the full incidence plane on any plane of projective three-space,
perspective triangles have collinear corresponding side intersections. -/
def inducedPlaneDesarguesian : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) (π : S.Plane),
    ConfigurationSpec.desarguesianValue (SpaceSpec.planeValue S π)

end JointGeometry.DesarguesInSpaceSpec
