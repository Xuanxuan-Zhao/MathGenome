import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbFunctor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.MOD05

/-- The law proof only packages the inverse-image maps into a presheaf. -/
def projectiveLineHilbert : Prop :=
  ∀ (S : Scheme.{u}) (d : ℕ), ∃ h : Hilb.Laws (projectiveSpace S 1) d,
    Nonempty ((Hilb.presheaf (projectiveSpace S 1) d h).RepresentableBy
      (projectiveSpace S d))

end Specs.GeoVolumeTwo.MOD05
