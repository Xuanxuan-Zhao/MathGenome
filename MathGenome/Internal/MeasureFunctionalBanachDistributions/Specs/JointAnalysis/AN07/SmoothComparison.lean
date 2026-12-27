import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Distributions.CompactDistributionsAndSmoothDual

namespace JointAnalysis.AN07.Expected
open TopologicalSpace P102.U4
open ExpandedFA.Distributions in
def smoothComparison : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)),
  ∃ S : P102.U4.SmoothFunctions 𝕜 Ω ≃L[𝕜] ExpandedFA.Distributions.SmoothFunctions 𝕜 (coordOpen Ω),
    (∀ f, (S f).val = f.val ∘ (coordinates d).symm) ∧
    ∀ (φ : TestSpace 𝕜 Ω) (ψ : Tests 𝕜 (coordOpen Ω)),
      ⇑ψ = φ ∘ (coordinates d).symm →
      S (testToSmooth 𝕜 φ) = testToSmoothLM 𝕜 (coordOpen Ω) ψ
end JointAnalysis.AN07.Expected
