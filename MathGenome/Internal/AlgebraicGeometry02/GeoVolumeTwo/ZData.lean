import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData

universe u
noncomputable section

namespace GeoVolumeTwo.ZData

abbrev cohomology : Specs.GeoVolumeTwo.ZData.cohomologyType.{u} :=
  @GeoVolumeTwo.cohomology.{u}

abbrev baseCohomology : Specs.GeoVolumeTwo.ZData.baseCohomologyType.{u} :=
  @GeoVolumeTwo.baseCohomology.{u}

abbrev higherDirectImage : Specs.GeoVolumeTwo.ZData.higherDirectImageType.{u} :=
  @GeoVolumeTwo.higherDirectImage.{u}

abbrev cohomologyDimension : Specs.GeoVolumeTwo.ZData.cohomologyDimensionType.{u} :=
  @GeoVolumeTwo.cohomologyDimension.{u}

abbrev HasFiniteCohomology : Specs.GeoVolumeTwo.ZData.HasFiniteCohomologyType.{u} :=
  @GeoVolumeTwo.HasFiniteCohomology.{u}

abbrev eulerCharacteristic : Specs.GeoVolumeTwo.ZData.eulerCharacteristicType.{u} :=
  @GeoVolumeTwo.eulerCharacteristic.{u}

end GeoVolumeTwo.ZData
