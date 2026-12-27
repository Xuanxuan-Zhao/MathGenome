import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.DyadicIntervals
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_04
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open MeasureTheory
open scoped ENNReal lp
namespace Specs.JointAnalysis.AN03.HarmonicPettis
open UnitVolume DyadicIntervals D01_04

def harmonicType := ∀ (𝕜 : Type) [RCLike 𝕜], CompletedValue → ℓ²(ℕ, 𝕜)

def harmonicValue : harmonicType := fun 𝕜 _ =>
  stepValue (fun k => ((2 : ℝ)^(k+1) / (k+1 : ℝ)) •
    (lp.single 2 k (1 : 𝕜) : ℓ²(ℕ, 𝕜)))

def harmonic_example : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    StronglyMeasurable (harmonicValue 𝕜) ∧
    (∫⁻ x, ‖harmonicValue 𝕜 x‖ₑ ∂lebesgueVolumeValue) = ∞ ∧
    PettisIntegrableValue 𝕜 lebesgueVolumeValue (harmonicValue 𝕜) ∧
    ∀ A, MeasurableSet A → ∃ y : ℓ²(ℕ, 𝕜),
      RepresentsValue 𝕜 lebesgueVolumeValue (harmonicValue 𝕜) A y ∧
      ∀ k : ℕ, y k = (((2 : ℝ)^(k+1) / (k+1 : ℝ)) *
        (lebesgueVolumeValue (A ∩ JValue k)).toReal) • (1 : 𝕜)

end Specs.JointAnalysis.AN03.HarmonicPettis
