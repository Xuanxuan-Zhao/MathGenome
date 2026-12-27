import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01

open MeasureTheory
universe u v w
namespace Specs.JointAnalysis.AN03.ClosedDensity

def exists_density : Prop :=
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (μ : Measure X) (Y : Submodule 𝕜 E) (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    IsClosed (Y : Set E) → D01_01.BochnerIntegrableValue μ f →
    (∀ A, MeasurableSet A → (∫ x in A, f x ∂μ) ∈ Y) →
    (∀ᵐ x ∂μ, f x ∈ Y) ∧
      ∃ g : X → Y, D01_01.BochnerIntegrableValue μ g ∧ (fun x => (g x : E)) =ᵐ[μ] f

end Specs.JointAnalysis.AN03.ClosedDensity
