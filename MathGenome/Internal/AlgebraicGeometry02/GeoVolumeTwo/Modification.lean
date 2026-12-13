import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Modification

universe u
noncomputable section

namespace GeoVolumeTwo.Modification

abbrev IsModification : Specs.GeoVolumeTwo.Modification.morphismPredicateType.{u} :=
  @GeoVolumeTwo.IsModification.{u}

abbrev IsNormalModification : Specs.GeoVolumeTwo.Modification.morphismPredicateType.{u} :=
  @GeoVolumeTwo.IsNormalModification.{u}

abbrev NormalModificationVanishing : Specs.GeoVolumeTwo.Modification.schemePredicateType.{u} :=
  @GeoVolumeTwo.NormalModificationVanishing.{u}

abbrev HasFiniteSurfaceModels : Specs.GeoVolumeTwo.Modification.schemePredicateType.{u} :=
  @GeoVolumeTwo.HasFiniteSurfaceModels.{u}

abbrev HasRationalSurfaceSingularity : Specs.GeoVolumeTwo.Modification.ringPredicateType.{u} :=
  @GeoVolumeTwo.HasRationalSurfaceSingularity.{u}

abbrev surfaceFieldBase : Specs.GeoVolumeTwo.Modification.surfaceBaseType.{u} :=
  @GeoVolumeTwo.surfaceFieldBase.{u}

abbrev surfaceSeriesBase : Specs.GeoVolumeTwo.Modification.surfaceBaseType.{u} :=
  @GeoVolumeTwo.surfaceSeriesBase.{u}

end GeoVolumeTwo.Modification
