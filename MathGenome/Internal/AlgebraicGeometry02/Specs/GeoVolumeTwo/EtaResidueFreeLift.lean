import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.EtaResidueFreeLift

def liftResidue : Prop :=
  ∀ {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (x : X.left), X.hom x = closedPoint D → (X.hom.residueFieldMap x).hom.Finite →
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (_ : Algebra D A) (_ : Module.Finite D A) (_ : Module.Free D A)
      (a : A →+* X.left.residueField x),
      (maximalIdeal D).map (algebraMap D A) = maximalIdeal A ∧
      Function.Surjective a ∧
      Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom (algebraMap D A)) =
        X.left.fromSpecResidueField x ≫ X.hom

end Specs.GeoVolumeTwo.EtaResidueFreeLift
