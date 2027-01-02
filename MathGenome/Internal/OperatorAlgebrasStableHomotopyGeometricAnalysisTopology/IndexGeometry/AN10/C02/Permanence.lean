import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C02.Permanence
open IndexGeometry.AN10.Star
open ExpandedFA.CStar
universe u

/-- A star subalgebra contains the ambient identity. This also applies
when the ambient algebra is a forced C*-unitization. -/
theorem spectral_permanence :
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → ∀ b : B, spectrum ℂ b = unitalSpectrum A (b : A) :=
  SpectralPermanence.spectral_permanence

theorem unital_selfAdjoint_spectrum :
  ∀ (A : Type u) [CStarAlgebra A] (a : A), IsSelfAdjoint a →
    ∀ z ∈ unitalSpectrum A a, z.im = 0 :=
  SelfAdjointSpectrumNormalRadius.unital_selfAdjoint_spectrum

theorem unital_normal_radius :
  ∀ (A : Type u) [CStarAlgebra A] (a : A), IsStarNormal a →
    sSup ((fun z : ℂ => ‖z‖) '' unitalSpectrum A a) = ‖a‖ :=
  SelfAdjointSpectrumNormalRadius.unital_normal_radius

theorem nonunital_selfAdjoint_spectrum :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), IsSelfAdjoint a →
    ∀ z ∈ nonunitalSpectrum A a, z.im = 0 :=
  SelfAdjointSpectrumNormalRadius.nonunital_selfAdjoint_spectrum

theorem nonunital_normal_radius :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), IsStarNormal a →
    sSup ((fun z : ℂ => ‖z‖) '' nonunitalSpectrum A a) = ‖a‖ :=
  SelfAdjointSpectrumNormalRadius.nonunital_normal_radius

end IndexGeometry.AN10.C02.Permanence
