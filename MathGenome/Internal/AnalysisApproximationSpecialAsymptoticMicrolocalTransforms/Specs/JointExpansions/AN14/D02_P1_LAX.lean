import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SpectralLoop

open Set Filter Topology
namespace Specs.JointExpansions.AN14

def ordinaryDomainI (q : ℂ → ℂ) (T : Set ℂ) : Set (ℂ × ℂ) :=
  {z | z.1 ∈ T ∧ laxRI q z.2 z.1 ≠ 0}

def hamiltonCompatibilityIType : Prop :=
  ∀ {T : Set ℂ} {q p : ℂ → ℂ}, IsOpen T →
    DifferentiableOn ℂ q T → DifferentiableOn ℂ p T →
    (laxCompatibleI q p (ordinaryDomainI q T) ↔
      ∀ t ∈ T, HasDerivAt q (p t) t ∧ HasDerivAt p (6 * q t ^ 2 + t) t)

/-- The polynomial coefficient in the second row is the extension of
(Q - p²)/(x - q). The last two conditions express the state change and
the original scalar spectral equation away from q. -/
def regularSolutionI (t q p : ℂ) (ψ χ : ℂ → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 q,
    HasDerivAt ψ (p * ψ x + (x - q) * χ x) x ∧
    HasDerivAt χ ((4 * (x^2 + x*q + q^2) + 2*t) * ψ x - p * χ x) x ∧
    (x ≠ q → χ x = (deriv ψ x - p * ψ x) / (x - q) ∧
      HasDerivAt (deriv ψ)
        (1 / (x - q) * deriv ψ x +
          (4*x^3 + 2*t*x + 2*hamiltonianI t q p - p / (x - q)) * ψ x) x)

def apparentIType : Prop :=
  ∀ t q p : ℂ,
    (∀ a b : ℂ, ∃ ψ χ : ℂ → ℂ, ψ q = a ∧ χ q = b ∧ regularSolutionI t q p ψ χ) ∧
    ∃ f g u v : ℂ → ℂ, regularSolutionI t q p f u ∧ regularSolutionI t q p g v ∧
      ∀ᶠ x in 𝓝 q, x ≠ q → f x * deriv g x - g x * deriv f x ≠ 0

def painleveILaxType : Prop :=
  hamiltonCompatibilityIType ∧ apparentIType ∧ spectralLoopIType

end Specs.JointExpansions.AN14
