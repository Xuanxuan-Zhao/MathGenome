import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FourierInterchange

open MeasureTheory P102.U4
open scoped FourierTransform
namespace JointAnalysis.AN11.Expected

def cutoffConvolution : Prop :=
  ∀ {d : ℕ} (w : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport w))
    (a : WholeTests d ℂ) (ξ : Space d),
    let f := fun η => (𝓕 (testToSchwartzCLM d ℂ a)) (ξ - η) * compactFourierValue w h η
    Integrable f ∧ localizedFourierValue w a ξ = ∫ η, f η

/-- The sphere is closed in the ambient space, so relative closedness
of the direction set in the sphere is equivalent to ambient closedness. -/
def coneDecay : Prop :=
  ∀ {d : ℕ} (w : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport w))
    (Γ Γ' : Set (Space d)), IsOpenConeValue Γ →
    RapidDecayOnValue (compactFourierValue w h) Γ →
    (∀ ξ ∈ Γ', ∀ t : ℝ, 0 < t → t • ξ ∈ Γ') →
    IsClosed (Γ' ∩ Metric.sphere 0 1) → Γ' ∩ Metric.sphere 0 1 ⊆ Γ →
    ∀ a : WholeTests d ℂ, RapidDecayOnValue
      (fun ξ => ∫ η, (𝓕 (testToSchwartzCLM d ℂ a)) (ξ - η) * compactFourierValue w h η) Γ'

end JointAnalysis.AN11.Expected
