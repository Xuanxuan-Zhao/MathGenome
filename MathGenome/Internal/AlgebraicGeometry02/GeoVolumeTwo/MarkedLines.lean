import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MarkedLines

universe u
noncomputable section
namespace GeoVolumeTwo.MarkedLines

abbrev thickeningHomeomorph : Specs.GeoVolumeTwo.MarkedLines.thickeningHomeomorphType.{u} :=
  @GeoVolumeTwo.thickeningHomeomorph.{u}

abbrev thickeningIdeal : Specs.GeoVolumeTwo.MarkedLines.thickeningIdealType.{u} :=
  @GeoVolumeTwo.thickeningIdeal.{u}

abbrev MarkedLineLift : Specs.GeoVolumeTwo.MarkedLines.MarkedLineLiftType.{u} :=
  @GeoVolumeTwo.MarkedLineLift.{u}

abbrev groupoid : Specs.GeoVolumeTwo.MarkedLines.groupoidType.{u} :=
  @GeoVolumeTwo.MarkedLineLift.groupoid.{u}

end GeoVolumeTwo.MarkedLines
