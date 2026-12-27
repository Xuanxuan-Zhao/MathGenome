import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactFrequency
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz

open MeasureTheory P102.U4
open scoped FourierTransform
namespace JointAnalysis.AN11.Expected

def fourierInterchange : Prop :=
  ∀ {d : ℕ} (u : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport u))
    (ψ : SchwartzMap (Space d) ℂ),
    Integrable (fun ξ => compactFourierValue u h ξ * ψ ξ) ∧
    compactExtensionValue u h (schwartzToSmooth d ℂ (𝓕 ψ)) =
      ∫ ξ, compactFourierValue u h ξ * ψ ξ

end JointAnalysis.AN11.Expected
