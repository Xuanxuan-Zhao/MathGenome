import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.LinearPDE.Topics.P201.Hyperbolic

namespace FourVolumes.EQ01.C04_08.Spec
open P201Specs.Wave P201Specs.Wave.Cauchy

/-- EQ01-C04-08. In the Fourier transform used by embeddedFourier the
angular variable ξ is 2π times the transform variable ζ. The family in
cauchyForField is chosen before the data. Its displacement is the H¹
Bochner formula, with uniqueness of displacement and velocity on Ici 0. -/
def wavePropagator : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℝ), 0 < c →
    (∀ ζ : Spatial.Spec.Space n, frequency n c ζ = c * ‖(2 * Real.pi) • ζ‖) ∧
    (∀ t : ℝ, sineSymbol t (frequency n c 0) = t) ∧
    cauchyForField n ℝ c Complex.ofRealCLM ∧
    cauchyForField n ℂ c (ContinuousLinearMap.id ℝ ℂ)

end FourVolumes.EQ01.C04_08.Spec
