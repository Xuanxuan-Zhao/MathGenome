import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.MeyersSerrin

/-! AN11-C04-02. Both sequential density statements include convergence of
the sum of the derivative errors. The extension also works at infinity. -/
open TopologicalSpace P102.U4
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

/-- Smooth representatives on the open set, with no boundary regularity. -/
def SobolevSmoothDensity : Prop := MeyersSerrinExpected.SmoothDensity

/-- Approximation by compactly supported smooth tests on the whole space. -/
def SobolevWholeSpaceDensity : Prop := WholeSpaceDensityExpected.Density

def SobolevZeroExtension : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d)) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
    ∃ E : SobolevZero 𝕜 Ω m p →ₗᵢ[𝕜] Sobolev (d := d) 𝕜 ⊤ m p,
      (∀ u, sobolevUnderlying (E u) = lpZeroExtension Ω p (sobolevUnderlying u.val)) ∧
      (∀ u α, sobolevDerivative (E u) α = lpZeroExtension Ω p (sobolevDerivative u.val α)) ∧
      (∀ u, ‖E u‖ = ‖u.val‖)

end JointAnalysis.AN11.Expected
