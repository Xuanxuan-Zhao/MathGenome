import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFPTests
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

open MeasureTheory Set
namespace A056.OT.FourierPDESpec

def equation : Prop :=
  ∀ {n : ℕ} {κ : ℝ} {μ : ℝ → ProbabilityMeasure (E n)}, 0 ≤ κ →
    IsFokkerPlanckSolution (ouPotential κ) (μ 0) μ →
    (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      Integrable (fun x => ‖x‖ ^ 2) (μ t : Measure (E n)) ∧
      (∫ x, ‖x‖ ^ 2 ∂(μ t : Measure (E n))) ≤ C) →
    let h := fun t => charFun (μ t : Measure (E n))
    ContinuousOn (fun z : ℝ × E n => h z.1 z.2) (Ici 0 ×ˢ univ) ∧
    ContDiffOn ℝ 1 (fun z : ℝ × E n => h z.1 z.2) (Ioi 0 ×ˢ univ) ∧
    ∀ t : ℝ, 0 < t → ∀ ξ : E n,
      HasDerivAt (fun s => h s ξ)
        (-(‖ξ‖ : ℂ)^2 * h t ξ - κ * fderiv ℝ (h t) ξ ξ) t

end A056.OT.FourierPDESpec
