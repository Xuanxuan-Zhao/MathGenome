import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA03
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA13

open AlgebraicGeometry CategoryTheory Limits
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
namespace Specs.GeoVolumeTwo.EtaSmoothField
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1000000

/-- The two positive higher direct images in the field test for ETA06.
Use the canonical fraction field of the normal domain. -/
def vanishing : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (FractionRing A)] (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra (FractionRing A) K] (d : ℕ), 0 < d → IsUnit (d : A) →
    ∀ (c : continuousChange.{u}) (q : ℕ), 0 < q →
    let i := Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A) K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
    IsZero ((Rq (A := AddCommGrpCat.{u}) c i q).obj (ETAA03.coeff _ d)) ∧
    ∀ (V : Scheme.{u}) [IsAffine V] (f : V ⟶ Spec (.of A))
      [SmoothOfRelativeDimension 1 f],
      IsZero ((Rq (A := AddCommGrpCat.{u}) c (pullback.fst f i) q).obj (ETAA03.coeff _ d))

end Specs.GeoVolumeTwo.EtaSmoothField
