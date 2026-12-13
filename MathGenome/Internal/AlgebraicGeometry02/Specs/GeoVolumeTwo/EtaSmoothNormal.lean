import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import Mathlib.RingTheory.Smooth.IntegralClosure

open TensorProduct
universe u
namespace Specs.GeoVolumeTwo.EtaSmoothNormal

/-- Affine formulation. The generic fibre is Spec(B ⊗[A] Frac(A)).
Clopen irreducible components are also the connected components. -/
def smoothNormal : Prop :=
  ∀ (A B : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Algebra.Smooth A B],
    (∀ p : Ideal B, ∀ [p.IsPrime], IsDomain (Localization.AtPrime p) ∧
      IsIntegrallyClosed (Localization.AtPrime p)) ∧
    (irreducibleComponents (PrimeSpectrum B)).Finite ∧
    (∀ C ∈ irreducibleComponents (PrimeSpectrum B), IsClopen C) ∧
    Set.BijOn (fun C => PrimeSpectrum.comap
      (algebraMap B (B ⊗[A] FractionRing A)) ⁻¹' C)
      (irreducibleComponents (PrimeSpectrum B))
      (irreducibleComponents (PrimeSpectrum (B ⊗[A] FractionRing A)))

end Specs.GeoVolumeTwo.EtaSmoothNormal
