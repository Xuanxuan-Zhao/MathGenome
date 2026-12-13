import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CanonicalImprovement
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA12

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
universe u
namespace Specs.GeoVolumeTwo.CompletedResolution

def existence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    let R := MvPowerSeries (Fin 2) k
    ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
      [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)]
      [Algebra R A] [Module.Finite R A], Function.Injective (algebraMap R A) →
      ringDimension A = 2 →
    ∀ (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
      [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra K L]
      [IsScalarTower R A L] [IsScalarTower R K L] [Algebra.IsSeparable K L],
      ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec A) (n : ℕ),
        PointSequence (Spec A) {closedPoint A} true Y f n ∧
        ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)

end Specs.GeoVolumeTwo.CompletedResolution
