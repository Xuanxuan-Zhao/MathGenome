import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedDerivedPullback

open AlgebraicGeometry CategoryTheory
universe u
namespace Specs.GeoVolumeTwo.AffineQuotientCohomology

def propagate : Prop :=
  ∀ (R : CommRingCat.{u}) (A D : CochainComplex (Spec R).Modules ℤ),
    (∃ (f : A ⟶ A) (g : A ⟶ D) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact) →
    (∀ n : ℤ, (A.homology n).IsQuasicoherent) →
    ∀ n : ℤ, (D.homology n).IsQuasicoherent

end Specs.GeoVolumeTwo.AffineQuotientCohomology
