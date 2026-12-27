import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.DistributionSupport

open P102.U4 MeasureTheory TopologicalSpace
namespace JointAnalysis.AN11.C02_01.Expected

def regularEmbedding : Prop :=
  RegularDerivativesExpected.Pairing ∧ RegularDerivativesExpected.Injectivity

def differentiation : Prop :=
  RegularDerivativesExpected.DerivativeFormula ∧ SupportExpected.DerivativeSupport ∧
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (α : MultiIndex d),
    @Continuous _ _ (distributionWeakTopology 𝕜 Ω) (distributionWeakTopology 𝕜 Ω)
      (distributionPartial α) ∧
    @Continuous _ _ (distributionStrongTopology 𝕜 Ω) (distributionStrongTopology 𝕜 Ω)
      (distributionPartial α)

def smoothMultiplication : Prop :=
  OperationsExpected.MultiplicationOperations ∧ SupportExpected.MultiplierSupport ∧
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (M : TestMultiplierFamily 𝕜 Ω), HasMultiplierGraph M →
    ∀ (a : SmoothCoefficient 𝕜 Ω) (T : DistributionSpace 𝕜 Ω) (φ : TestSpace 𝕜 Ω),
      transposeMultiplier M a T φ = T (coefficientTestProduct a φ)

def restriction : Prop :=
  OperationsExpected.RestrictionOperations ∧ SupportExpected.RestrictionSupport ∧
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (V Ω : Opens (Space d)) (h : V ≤ Ω)
    (T : DistributionSpace 𝕜 Ω), restrictDistribution h T = T.comp (zeroExtension 𝕜 h)

def weakRepresentative : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (α : MultiIndex d)
    (T : DistributionSpace 𝕜 Ω) (g : Space d → 𝕜), LocallyIntegrableOn g Ω volume →
      (regularDistribution Ω g = distributionPartial α T ↔
        ∀ φ : TestSpace 𝕜 Ω, (∫ x in Ω, g x * φ x) =
          (-1 : 𝕜) ^ α.card * T (testPartialWord Ω (α.sort (· ≤ ·)) φ))

def weakDerivative : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (α : MultiIndex d)
    (f g : Space d → 𝕜), LocallyIntegrableOn f Ω volume → LocallyIntegrableOn g Ω volume →
      (regularDistribution Ω g = distributionPartial α (regularDistribution Ω f) ↔
        ∀ φ : TestSpace 𝕜 Ω, (∫ x in Ω, g x * φ x) =
          (-1 : 𝕜) ^ α.card * ∫ x in Ω, f x * multiPartial φ α x)

end JointAnalysis.AN11.C02_01.Expected
