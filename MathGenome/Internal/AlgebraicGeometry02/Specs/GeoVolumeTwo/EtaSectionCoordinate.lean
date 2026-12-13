import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.Etale

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.EtaSectionCoordinate

def sectionCoordinate : Prop :=
  ∀ {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (X : SchemeOverRing D) [SmoothOfRelativeDimension 1 X.hom]
    (s : Spec (.of D) ⟶ X.left), s ≫ X.hom = 𝟙 _ →
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra D B) (_ : IsNoetherianRing B)
      (j : Spec (.of B) ⟶ X.left) (r : B →ₐ[D] D) (g : MvPolynomial Unit D →ₐ[D] B),
      IsOpenImmersion j ∧ j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap D B)) ∧
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ j = s ∧
      g.toRingHom.Etale ∧ r (g (MvPolynomial.X ())) = 0

end Specs.GeoVolumeTwo.EtaSectionCoordinate
