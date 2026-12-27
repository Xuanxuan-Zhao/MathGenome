import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UnitVolume
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.VectorRnFailure

open MeasureTheory Set ExpandedFA.PartIV.VectorRnFailureSpec
open scoped symmDiff

namespace Specs.JointAnalysis.AN03.IndicatorRange
open UnitVolume Variation

def Statement {X : Type} [MeasurableSpace X] (ν : Measure X) (D : ℕ → Set X) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜], ∃ m : VectorMeasure X (Lp 𝕜 1 ν),
    (∀ A, MeasurableSet A → (m A : X → 𝕜) =ᵐ[ν] A.indicator (fun _ => 1)) ∧
    OrderedAdditiveValue m ∧ m.variation = ν ∧ AbsolutelyContinuousValue m ν ∧
    (∀ A B, MeasurableSet A → MeasurableSet B → dist (m A) (m B) = ν.real (A ∆ B)) ∧
    (∀ n, MeasurableSet (D n) ∧ ν (D n) = 1 / 2) ∧
    (∀ i j, i ≠ j → dist (m (D i)) (m (D j)) = 1 / 2) ∧
    ¬ IsCompact (closure (range m))

def borel : Prop := Statement borelVolumeValue DyadicHalf
def completed : Prop := Statement lebesgueVolumeValue DyadicHalf

end Specs.JointAnalysis.AN03.IndicatorRange
