import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

open AlgebraicGeometry CategoryTheory
universe u

namespace Specs.GeoVolumeTwo.EtaEnvelope
open _root_.GeoVolumeTwo

/-- The ambient finite locally free cover in ETA-A09.
We use the equivalent finite, flat and locally finitely presented criterion
(Stacks Project, Tag 02KB). -/
def envelope : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    let P := (projectiveSpace (Spec (CommRingCat.of R)) 1).left
    ∀ (Y : Over P), IsFinite Y.hom →
      ∃ (Z : Over P) (i : Y ⟶ Z), IsClosedImmersion i.left ∧
        IsFinite Z.hom ∧ Flat Z.hom ∧ LocallyOfFinitePresentation Z.hom

end Specs.GeoVolumeTwo.EtaEnvelope
