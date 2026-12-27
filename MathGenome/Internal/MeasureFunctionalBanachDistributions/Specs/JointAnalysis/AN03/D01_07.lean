import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.HarmonicPettis
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01

noncomputable section
open MeasureTheory
open scoped ENNReal lp Classical
namespace Specs.JointAnalysis.AN03.D01_07
open UnitVolume HarmonicPettis D01_01 D01_04

def harmonic_obstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    AEStronglyMeasurable (harmonicValue 𝕜) lebesgueVolumeValue ∧
    PettisIntegrableValue 𝕜 lebesgueVolumeValue (harmonicValue 𝕜) ∧
    (∫⁻ x, ‖harmonicValue 𝕜 x‖ₑ ∂lebesgueVolumeValue) = ∞ ∧
    ¬ BochnerIntegrableValue lebesgueVolumeValue (harmonicValue 𝕜)

def basis_obstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    let f : CompletedValue → ℓ²(CompletedValue, 𝕜) := fun t => lp.single 2 t (1 : 𝕜)
    (∀ t, ‖f t‖ = 1) ∧
    (∀ t s, t ≠ s → ‖f t - f s‖ = Real.sqrt 2) ∧
    (∀ L : ℓ²(CompletedValue, 𝕜) →L[𝕜] 𝕜, (Function.support (fun t => L (f t))).Countable) ∧
    PettisIntegrableValue 𝕜 lebesgueVolumeValue f ∧
    (∀ A, MeasurableSet A → RepresentsValue 𝕜 lebesgueVolumeValue f A 0) ∧
    ¬ AEStronglyMeasurable f lebesgueVolumeValue ∧
    ¬ BochnerIntegrableValue lebesgueVolumeValue f

end Specs.JointAnalysis.AN03.D01_07
