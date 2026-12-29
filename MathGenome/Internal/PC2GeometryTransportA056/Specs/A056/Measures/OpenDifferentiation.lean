import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Covering.Differentiation

open MeasureTheory Metric Filter
open scoped Topology MeasureTheory

namespace A056.OpenDifferentiationSpec

def ae_tendsto_ball_rnDeriv : Prop :=
  ∀ {d : ℕ} (ν μ : Measure (E d)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν],
    ∀ᵐ x ∂μ, Tendsto (fun r => ν (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 (ν.rnDeriv μ x))

def ae_tendsto_ball_average_norm_sub : Prop :=
  ∀ {d : ℕ} {μ : Measure (E d)} [IsLocallyFiniteMeasure μ]
    {F : Type} [NormedAddCommGroup F] {f : E d → F}, LocallyIntegrable f μ →
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0)

end A056.OpenDifferentiationSpec
