import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UnitVolume
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set

namespace Specs.JointAnalysis.AN03.C03_14

def Failure {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜], ∃ m : VectorMeasure X (Lp 𝕜 1 μ),
    (∀ A, MeasurableSet A → (m A : X → 𝕜) =ᵐ[μ] A.indicator (fun _ => 1)) ∧
    Variation.OrderedAdditiveValue m ∧ m.variation = μ ∧
    Variation.BoundedVariationValue m ∧ Variation.AbsolutelyContinuousValue m μ ∧
    (¬ ∃ f : X → Lp 𝕜 1 μ, Integrable f μ ∧
      ∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂μ) ∧
    ¬ C03_12.RNPValue.{0,0} (Lp 𝕜 1 μ)

def borel : Prop := Failure UnitVolume.borelVolumeValue
def completed : Prop := Failure UnitVolume.lebesgueVolumeValue

end Specs.JointAnalysis.AN03.C03_14
