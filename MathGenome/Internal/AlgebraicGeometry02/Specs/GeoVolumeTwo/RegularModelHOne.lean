import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PointSteps

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.IntegralSchemeNormalization

universe u
namespace Specs.GeoVolumeTwo.RegularModelHOne

/-- Vanishing on the finite normalization of a blowup of the formal plane.
The integral structure on the blowup is the input to scheme normalization. -/
def vanishing : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (I : (Spec (surfaceSeriesBase k)).IdealSheafData), I ≠ ⊥ →
    let B := (blowup (Spec (surfaceSeriesBase k)) I).left
    ∀ [IsIntegral B], IsFinite (fromNormalization B) →
      let T := normalization B
      Subsingleton ((cohomology (X := T) ⊤ 1).obj (SheafOfModules.unit.{u} T.ringCatSheaf))

end Specs.GeoVolumeTwo.RegularModelHOne
