import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01

open MeasureTheory D11.Ch20.IntegralPairing D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.D02_06

def duality : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜] (μ : Measure X),
    D02_01.localizableValue μ →
    Isometry (pairing (𝕜 := 𝕜) μ 1 ∞) ∧ Function.Bijective (pairing (𝕜 := 𝕜) μ 1 ∞)

def converse : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), semifinite μ →
    Function.Surjective (pairing (𝕜 := ℝ) μ 1 ∞) → D02_01.localizableValue μ

end Specs.JointAnalysis.AN03.D02_06
