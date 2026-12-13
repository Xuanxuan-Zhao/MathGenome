import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA01

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.MOD01

/-- Chapter 13, Theorem 13.1. -/
def structureTheorem : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
    IsAbelianVariety A →
      Smooth A.hom ∧ IsCommMonObj A ∧ ClassicallyProjective A.hom

end Specs.GeoVolumeTwo.MOD01
