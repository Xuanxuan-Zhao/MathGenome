import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

universe u
namespace GeoVolumeTwo.Mot.MappingColimits.Expected

def colimits : Prop := HasSmallColimits.{u+1,u} Spaces.{u}

end GeoVolumeTwo.Mot.MappingColimits.Expected
