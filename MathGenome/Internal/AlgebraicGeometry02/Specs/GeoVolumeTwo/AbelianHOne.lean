import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StructureKunneth

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.StructureKunneth

universe u
namespace Specs.GeoVolumeTwo.AbelianHOne

/-- The degree-one bound used in the proof of MOD09, over the original field. -/
def dimensionBound : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
    IsAbelianVariety A → ∀ g : ℕ, schemeDimension A.left = (g : WithBot ℕ∞) →
      Module.rank k (H A 1) ≤ (g : Cardinal)

end Specs.GeoVolumeTwo.AbelianHOne
