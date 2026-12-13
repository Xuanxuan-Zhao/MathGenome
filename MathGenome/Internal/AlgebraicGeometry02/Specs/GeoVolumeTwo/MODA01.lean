import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.MODA01

def projective : Prop :=
  ∀ {k : Type u} [Field k] (G : SchemeOverRing k) [GrpObj G]
    [Smooth G.hom] [IsProper G.hom] [GeometricallyConnected G.hom],
    ClassicallyProjective G.hom

end Specs.GeoVolumeTwo.MODA01
