import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.Etale

open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

namespace Specs.GeoVolumeTwo.EtaEtalePointLift
open _root_.GeoVolumeTwo

def liftPoint : Prop :=
  ∀ {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (x : X.left), X.hom x = closedPoint D → (X.hom.residueFieldMap x).hom.Finite →
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra D A]
      [Module.Finite D A] [Module.Free D A],
      (maximalIdeal D).map (algebraMap D A) = maximalIdeal A →
      ∀ (a : A →+* X.left.residueField x), Function.Surjective a →
      Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom (algebraMap D A)) =
        X.left.fromSpecResidueField x ≫ X.hom →
      ∃ (B : Type u) (_ : CommRing B) (h : A →+* B) (_ : h.Etale)
        (p : Ideal B) (_ : p.IsPrime) (E : Type u) (_ : CommRing E) (_ : IsLocalRing E)
        (_ : Algebra B E) (_ : IsLocalization.AtPrime E p) (_ : IsNoetherianRing E)
        (s : Spec (.of E) ⟶ X.left),
        s ≫ X.hom = Spec.map (CommRingCat.ofHom
          ((algebraMap B E).comp (h.comp (algebraMap D A)))) ∧ s (closedPoint E) = x

end Specs.GeoVolumeTwo.EtaEtalePointLift
