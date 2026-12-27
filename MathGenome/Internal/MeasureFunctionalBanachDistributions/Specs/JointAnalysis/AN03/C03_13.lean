import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ReflexiveRange

open MeasureTheory TopologicalSpace Filter
open ExpandedFA.P1.C04CanonicalMap.Spec
open scoped ENNReal
universe u v

namespace Specs.JointAnalysis.AN03.C03_13

def density : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E →
    ∀ (μ : Measure X) [SigmaFinite μ] (m : VectorMeasure X E),
    Variation.BoundedVariationValue m → Variation.AbsolutelyContinuousValue m μ →
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let V := (Submodule.span 𝕜 (m '' {A | MeasurableSet A})).topologicalClosure
    SeparableSpace V ∧
    ∃ g : X → E, StronglyMeasurable g ∧ Integrable g μ ∧
      (∀ x, g x ∈ V) ∧
      (∀ A, MeasurableSet A → m A = ∫ x in A, g x ∂μ) ∧
      (∀ A, MeasurableSet A →
        m.variation A = ∫⁻ x in A, ‖g x‖ₑ ∂μ ∧
        m.variation.real A = ∫ x in A, ‖g x‖ ∂μ) ∧
      ∀ f : X → E, Integrable f μ →
        (∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂μ) → f =ᵐ[μ] g

def reflexive_RNP : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E →
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    C03_12.RNPValue.{v,u} E

end Specs.JointAnalysis.AN03.C03_13
