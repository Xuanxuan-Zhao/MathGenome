import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo.Elliptic
universe u

namespace Specs.GeoVolumeTwo.EllipticSpread

/-- The stage can be an open subscheme of an affine Noetherian model.
The cartesian comparison preserves the marked section. -/
def spread : Prop :=
  ∀ (B : Scheme.{u}) [IsAffine B] (b : B ⟶ base) (F : Family B),
    ∃ (S : Scheme.{u}) (_ : AlgebraicGeometry.IsNoetherian S)
      (s : S ⟶ base) (g : B ⟶ S) (G : Family S) (p : F.E ⟶ G.E),
      g ≫ s = b ∧ IsPullback p F.π G.π g ∧ F.origin ≫ p = g ≫ G.origin

end Specs.GeoVolumeTwo.EllipticSpread
