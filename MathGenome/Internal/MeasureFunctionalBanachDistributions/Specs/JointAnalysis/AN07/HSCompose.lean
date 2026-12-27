import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal

namespace JointAnalysis.AN07.HSCompose.Spec
universe u v w z

def NuclearComposition : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {G : Type w} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    {F : Type z} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (B : H →L[𝕜] G) (A : G →L[𝕜] F) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    (∀ (n : ℕ) (e : Fin n → H), Orthonormal 𝕜 e → ∑ i, ‖B (e i)‖ ^ 2 ≤ b ^ 2) →
    (∀ (n : ℕ) (e : Fin n → G), Orthonormal 𝕜 e → ∑ i, ‖A (e i)‖ ^ 2 ≤ a ^ 2) →
    ∃ φ y, Specs.JointAnalysis.AN07.IsNuclearRepresentation (A.comp B) φ y ∧
      Specs.JointAnalysis.AN07.nuclearCost φ y ≤ a * b

end JointAnalysis.AN07.HSCompose.Spec
