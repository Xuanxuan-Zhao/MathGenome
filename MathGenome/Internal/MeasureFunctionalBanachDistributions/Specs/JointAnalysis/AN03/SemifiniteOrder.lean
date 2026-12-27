import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp

open MeasureTheory D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.SemifiniteOrder

def ae_le_of_setIntegral_le : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, semifinite μ →
    ∀ {u v : X → ℝ}, Measurable u → Measurable v →
    (∃ C : ℝ, ∀ x, ‖u x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖v x‖ ≤ C) →
    (∀ E : Set X, MeasurableSet E → μ E < ∞ →
      (∫ x in E, u x ∂μ) ≤ ∫ x in E, v x ∂μ) →
    ∀ᵐ x ∂μ, u x ≤ v x

def ae_le_of_L1_tests : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, semifinite μ →
    ∀ {u v : X → ℝ}, Measurable u → Measurable v →
    (∃ C : ℝ, ∀ x, ‖u x‖ ≤ C) → (∃ C : ℝ, ∀ x, ‖v x‖ ≤ C) →
    (∀ f : Lp ℝ 1 μ, (∀ᵐ x ∂μ, 0 ≤ f x) →
      (∫ x, f x * u x ∂μ) ≤ ∫ x, f x * v x ∂μ) →
    ∀ᵐ x ∂μ, u x ≤ v x

end Specs.JointAnalysis.AN03.SemifiniteOrder
