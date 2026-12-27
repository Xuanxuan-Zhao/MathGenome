import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01

open Set MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.LocalGlue

def glue : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), D02_01.localizableValue μ →
  ∀ (M : ℝ), 0 ≤ M →
  ∀ (f : (E : {s : Set X // MeasurableSet s ∧ μ s < ∞}) → E.val → ℝ),
    (∀ E, Measurable (f E)) →
    (∀ E x, |f E x| ≤ M) →
    (∀ E F, ∀ᵐ x ∂μ, ∀ (he : x ∈ E.val) (hf : x ∈ F.val),
      f E ⟨x, he⟩ = f F ⟨x, hf⟩) →
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ M) ∧
      ∀ F, ∀ᵐ x ∂μ, ∀ hf : x ∈ F.val, g x = f F ⟨x, hf⟩

end Specs.JointAnalysis.AN03.LocalGlue
