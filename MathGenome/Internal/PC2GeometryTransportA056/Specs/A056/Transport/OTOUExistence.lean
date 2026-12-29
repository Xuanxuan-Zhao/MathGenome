import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianKernel
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFPTests
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
namespace A056.OT.OUExistenceSpec

def derivative : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ → ∀ (φ : E n → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ → ∀ (x : E n) (t : ℝ), 0 < t →
    HasDerivAt (fun s => ∫ g, φ (ouMap κ s (x,g)) ∂stdGaussian (E n))
      (∫ g, fpGenerator (ouPotential κ) φ (ouMap κ t (x,g)) ∂stdGaussian (E n)) t

def existence : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ → ∀ μ : ProbabilityMeasure (E n), HasFiniteMoment 2 μ →
    IsFokkerPlanckSolution (ouPotential κ) μ (fun t => ouFlow κ t μ) ∧
    ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      HasFiniteMoment 2 (ouFlow κ t μ) ∧
      (∫ x, ‖x‖ ^ 2 ∂(ouFlow κ t μ : Measure (E n))) ≤ C

end A056.OT.OUExistenceSpec
