import MathGenome.Internal.MultivariableAnalysis.D04.C04.RegularLevel

namespace FourVolumeAnalysis.AN02

/-- Local graph through a regular point, with tangent kernel and curve velocities. -/
theorem regular_level_local : Specs.D04.C04.RegularLevel.regular_level_localType :=
  D04.RegularLevel.regular_level_local

/-- The geometry applies in particular to every graph used in the atlas. -/
theorem graph_geometry : Specs.D04.C04.RegularLevel.graph_geometryType :=
  D04.RegularLevel.graph_geometry

/-- Projection after parametrization gives mutually inverse changes of coordinates. -/
theorem graph_transitions : Specs.D04.C04.RegularLevel.graph_transitionsType :=
  D04.RegularLevel.graph_transitions

theorem regular_level_manifold : Specs.D04.C04.RegularLevel.regular_level_manifoldType :=
  D04.RegularLevel.regular_level_manifold

/-- No dimension bound on the target is needed when the level is empty. -/
theorem empty_level : Specs.D04.C04.RegularLevel.empty_levelType :=
  D04.RegularLevel.empty_level

end FourVolumeAnalysis.AN02
