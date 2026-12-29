import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDensityVersions
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def powerTails : Prop :=
  ∀ {d : ℕ} {q : ℝ}, 1 ≤ d → (d : ℝ) / (d + 2) < q → q < 1 →
    ∀ {μ : ProbabilityMeasure (E d)} {ρ : E d → ℝ≥0∞},
    HasFiniteMoment 2 μ → AEMeasurable ρ volume →
    volume.withDensity ρ = (μ : Measure (E d)) →
    Integrable (fun x : E d => (1 + ‖x‖ ^ 2) ^ (-q / (1 - q))) ∧
    Integrable (fun x => (ρ x).toReal ^ q) ∧
    (∫ x, (ρ x).toReal ^ q) ≤
      (1 + ∫ x, ‖x‖ ^ 2 ∂(μ : Measure (E d))) ^ q *
      (∫ x : E d, (1 + ‖x‖ ^ 2) ^ (-q / (1 - q))) ^ (1 - q)

def integrableNegativePart : Prop :=
  ∀ {d : ℕ} {q : ℝ}, 1 ≤ d → (d : ℝ) / (d + 2) < q → q < 1 →
    ∀ {μ : ProbabilityMeasure (E d)} {ρ : E d → ℝ≥0∞},
    HasFiniteMoment 2 μ → AEMeasurable ρ volume →
    volume.withDensity ρ = (μ : Measure (E d)) →
    ∀ {f : E d → ℝ} {C : ℝ}, AEStronglyMeasurable (fun x => max (-f x) 0) volume →
    (∀ᵐ x ∂volume, max (-f x) 0 ≤ C * ((ρ x).toReal + (ρ x).toReal ^ q)) →
    Integrable (fun x => max (-f x) 0)

end A056.OT.Spec
