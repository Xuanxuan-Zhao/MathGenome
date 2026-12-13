import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingExistence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistenceCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingColimits

universe u

namespace GeoVolumeTwo.MotMappingExistence

/-- The coherent nerve of Kan complexes admits all small limits and colimits. -/
theorem completeSpaces : Mot.MappingExistence.Expected.completeSpaces.{u} :=
  ⟨MotMappingLimits.limits.{u}, MotMappingColimits.colimits.{u}⟩

end GeoVolumeTwo.MotMappingExistence
