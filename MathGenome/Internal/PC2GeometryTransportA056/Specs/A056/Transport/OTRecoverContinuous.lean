import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEmbeddingEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_02

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- Recovery of a continuous density in the ambient compact metric space.
The approximating sequence is prescribed only on the eventual positive tail. -/
def recoverContinuous : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (m : ℕ → ProbabilityMeasure Z) (ν : ProbabilityMeasure Z),
    Tendsto m atTop (𝓝 ν) → ∀ r : Z → ℝ, Continuous r → (∀ x, 0 ≤ r x) →
    (∫ x, r x ∂ν.toMeasure) = 1 →
    let z := fun j => ∫ x, r x ∂(m j).toMeasure
    Tendsto z atTop (𝓝 1) ∧
    ∃ (μ : Pp Z 2 (by norm_num)) (σ : ℕ → Pp Z 2 (by norm_num)),
      μ.law.toMeasure = ν.toMeasure.withDensity (fun x => ENNReal.ofReal (r x)) ∧
      (∀ᶠ j in atTop, 0 < z j ∧
        (σ j).law.toMeasure = (m j).toMeasure.withDensity (fun x => ENNReal.ofReal (r x / z j)) ∧
        relativeEntropy (σ j).law (m j) =
          (((∫ x, r x * Real.log (r x) ∂(m j).toMeasure) / z j - Real.log (z j) : ℝ) : EReal)) ∧
      Tendsto (fun j => (σ j).law) atTop (𝓝 μ.law) ∧
      Tendsto (fun j => Wp (σ j) μ) atTop (𝓝 0) ∧
      Tendsto (fun j => relativeEntropy (σ j).law (m j)) atTop (𝓝 (relativeEntropy μ.law ν))

end A056.OT.Spec
