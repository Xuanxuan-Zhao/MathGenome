import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_04

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

/-- The two finite sums count zeros and poles inside R, including the origin. -/
def logDerivativeRadii : Prop :=
  ∀ g : Map, NonconstantMap g → ∃ C : ℝ, 0 < C ∧
    ∀ r s : ℝ, 1 ≤ r → r < s → ∃ R : ℝ,
      r + (s-r)/3 < R ∧ R < r + 2*(s-r)/3 ∧
      (∀ z : ℂ, ‖z‖ = R → g z ≠ sphereFinite 0 ∧ g z ≠ sphereInfty) ∧
      2*R*(proximity g R + proximity (meromorphicInv g) R)/(R-r)^2 ≤
        C*s*(1 + characteristic g s)/(s-r)^2 ∧
      (∑ᶠ z : ℂ, if ‖z‖ < R then (multiplicity g (sphereFinite 0) z : ℝ) else 0) +
      (∑ᶠ z : ℂ, if ‖z‖ < R then (multiplicity g sphereInfty z : ℝ) else 0) ≤
        C*s*(1 + characteristic g s)/(s-r)

end FourVolumeAnalysis.Nevanlinna.Expected
