import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CountingBridge

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

def logDerivativePointwise : Prop :=
  ∀ (F : Map), NonzeroMap F → ∀ r R : ℝ, 1 ≤ r → r < R →
    (∀ w : ℂ, ‖w‖ = R → F w ≠ sphereFinite 0 ∧ F w ≠ sphereInfty) →
    ∀ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)) →
    ∀ z : ℂ, ‖z‖ = r → F z ≠ sphereFinite 0 → F z ≠ sphereInfty →
    ‖deriv (scalarFinitePart F) z / scalarFinitePart F z‖ ≤
      2 * R / (R - r)^2 * (proximity F R + proximity (meromorphicInv F) R) +
      ∑ a ∈ S, ((multiplicity F (sphereFinite 0) a + multiplicity F sphereInfty a : ℕ) : ℝ) *
        (1 / ‖z - a‖ + 1 / (R - r))

end FourVolumeAnalysis.Nevanlinna.Expected
