import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LogDerivativePointwise

open D12Complex Real
namespace FourVolumeAnalysis.Nevanlinna.Expected

def logDerivativeMean : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ r : ℝ, 0 < r → ∀ a : ℂ,
      CircleIntegrable (fun z => (√‖z - a‖)⁻¹) 0 r ∧
      circleAverage (fun z => (√‖z - a‖)⁻¹) 0 r ≤ C * (√r)⁻¹) ∧
    ∀ (F : Map), NonzeroMap F → ∀ r R : ℝ, 1 ≤ r → r < R →
    (∀ w : ℂ, ‖w‖ = R → F w ≠ sphereFinite 0 ∧ F w ≠ sphereInfty) →
    ∀ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)) →
    proximity (meromorphicDiv (derivative F) F) r ≤
      2 * Real.log (1 + √(2 * R / (R - r)^2 * (proximity F R + proximity (meromorphicInv F) R)) +
        (↑(∑ a ∈ S, (multiplicity F (sphereFinite 0) a + multiplicity F sphereInfty a)) : ℝ) *
          (C * (√r)⁻¹ + (√(R - r))⁻¹))

end FourVolumeAnalysis.Nevanlinna.Expected
