import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RelativeMaximal
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OpenDifferentiation

open MeasureTheory Metric Filter Set
open scoped Topology MeasureTheory ENNReal

namespace A056.RelativeDifferentiationSpec

def density : Prop :=
  ∀ {d : ℕ} {μ : Measure (E d)} [IsLocallyFiniteMeasure μ] {s : Set (E d)},
    NullMeasurableSet s μ →
    ∀ᵐ x ∂μ, x ∈ s →
      Tendsto (fun r => μ (ball x r \ s) / μ (ball x r)) (𝓝[>] 0) (𝓝 0)

def relativeDifferentiation : Prop :=
  RelativeMaximalSpec.measurable_relativeMaximal ∧
  RelativeMaximalSpec.relativeMaximal_weak ∧
  OpenDifferentiationSpec.ae_tendsto_ball_rnDeriv ∧
  OpenDifferentiationSpec.ae_tendsto_ball_average_norm_sub ∧
  density

end A056.RelativeDifferentiationSpec
