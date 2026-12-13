import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCech

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.EtaAbsoluteClosed

/-- Affine opens in closed subschemes include the whole quotient and all its principal opens. -/
def absoluteClosed : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    {Z X : Scheme.{u}} (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (j : X ⟶ Z) [IsOpenImmersion j] [IsAffine X]
    (Λ : Type u) [CommRing Λ] (M : ModuleCat.{u} Λ) [Finite M]
    (q : ℕ), 0 < q → IsZero ((H (ModuleCat.{u} Λ) X q).obj ((constantMod X Λ).obj M))
end Specs.GeoVolumeTwo.EtaAbsoluteClosed
