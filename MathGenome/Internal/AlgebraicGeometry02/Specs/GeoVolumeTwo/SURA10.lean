import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ValuationDrop

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)

universe u
namespace Specs.GeoVolumeTwo.SURA10

/-- SUR-A10. The allowed centers are measured on the original surface. -/
def domination : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
    (f : Y ⟶ X), IsModification f → isNormal X → schemeDimension X = 2 →
    HasFiniteSurfaceModels X →
    ∃ (Z : Scheme.{u}) (b : Z ⟶ X) (n : ℕ),
      PointSequence X (isomorphismLocusValue (fromNormalization Y ≫ f))ᶜ true Z b n ∧
      Dominates b f

end Specs.GeoVolumeTwo.SURA10
