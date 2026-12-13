import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveBound

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.SURA06

def uniformBound : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ringChar (ResidueField A) = ringChar A →
    ∀ a : A, a ≠ 0 → ∃ N : ℕ, ∀ {W : Scheme.{u}} (f : W ⟶ Spec A),
      IsNormalModification f → Module.length A (GeoVolumeTwo.CurveBound.torsion f a) ≤ N

end Specs.GeoVolumeTwo.SURA06
