import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C02.Permanence.Spec
open IndexGeometry.AN10.Star.Spec
universe u

/-- A star subalgebra contains the ambient identity. This also applies
when the ambient algebra is a forced C*-unitization. -/
def spectral_permanence : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A),
    IsClosed (B : Set A) → ∀ b : B, spectrum ℂ b = unitalSpectrum A (b : A)

def unital_selfAdjoint_spectrum : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (a : A), IsSelfAdjoint a →
    ∀ z ∈ unitalSpectrum A a, z.im = 0

def unital_normal_radius : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (a : A), IsStarNormal a →
    sSup ((fun z : ℂ => ‖z‖) '' unitalSpectrum A a) = ‖a‖

def nonunital_selfAdjoint_spectrum : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), IsSelfAdjoint a →
    ∀ z ∈ nonunitalSpectrum A a, z.im = 0

def nonunital_normal_radius : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), IsStarNormal a →
    sSup ((fun z : ℂ => ‖z‖) '' nonunitalSpectrum A a) = ‖a‖

end IndexGeometry.AN10.C02.Permanence.Spec
