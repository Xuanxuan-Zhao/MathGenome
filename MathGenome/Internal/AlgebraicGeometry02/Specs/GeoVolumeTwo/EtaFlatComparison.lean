import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatAlgebra

/-! The correspondence and its comparison with ordered presentations use
the same probe quotients over every affine base. The shared interface fixes
the sign of the twist and the maps on overlaps. -/

universe u
namespace Specs.GeoVolumeTwo.EtaFlatComparison

def encode : Prop := EtaFlatAlgebra.encode.{u}
def decode : Prop := EtaFlatAlgebra.decode.{u}
def uniqueness : Prop := EtaFlatAlgebra.uniqueness.{u}
def restriction : Prop := EtaFlatAlgebra.restriction.{u}
def comparison : Prop := EtaFlatAlgebra.comparison.{u}

end Specs.GeoVolumeTwo.EtaFlatComparison
