import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Actions

namespace Geo05

universe u v

abbrev IsProperAction : Specs.Geo05.IsProperActionType.{u, v} :=
  @Specs.Geo05.IsProperAction

abbrev IsCocompactAction : Specs.Geo05.IsCocompactActionType.{u, v} :=
  @Specs.Geo05.IsCocompactAction

abbrev IsGeometricAction : Specs.Geo05.IsGeometricActionType.{u, v} :=
  @Specs.Geo05.IsGeometricAction

abbrev displacementSet : Specs.Geo05.displacementSetType.{u, v} :=
  @Specs.Geo05.displacementSet

abbrev IsOrbitNet : Specs.Geo05.IsOrbitNetType.{u, v} :=
  @Specs.Geo05.IsOrbitNet

abbrev HasFiniteDisplacements : Specs.Geo05.HasFiniteDisplacementsType.{u, v} :=
  @Specs.Geo05.HasFiniteDisplacements

abbrev HasOrbitHypotheses : Specs.Geo05.HasOrbitHypothesesType.{u, v} :=
  @Specs.Geo05.HasOrbitHypotheses

end Geo05
