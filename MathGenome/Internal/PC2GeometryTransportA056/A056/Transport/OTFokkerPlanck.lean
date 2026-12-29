import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFokkerPlanck

open MeasureTheory

namespace A056.OTFokkerPlanck

/-- Shared generator for the discrete variation and the limiting equation. -/
noncomputable abbrev generator {n : ℕ} (V φ : E n → ℝ) (x : E n) : ℝ :=
  fpGenerator V φ x

/-- Distributional equation together with narrow continuity and initial data. -/
abbrev solution {n : ℕ} (V : E n → ℝ) (μ₀ : ProbabilityMeasure (E n))
    (μ : ℝ → ProbabilityMeasure (E n)) : Prop :=
  IsFokkerPlanckSolution V μ₀ μ

end A056.OTFokkerPlanck
