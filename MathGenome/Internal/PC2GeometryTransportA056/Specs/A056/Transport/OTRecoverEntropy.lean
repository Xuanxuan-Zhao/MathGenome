import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- The L¹ distance of the two densities with respect to their common
dominating probability is the total variation norm of the difference. -/
def recoverEntropy : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ m : ProbabilityMeasure Z), relativeEntropy μ m < ⊤ →
    ∃ (r : ℕ → Z → ℝ) (ν : ℕ → ProbabilityMeasure Z),
      (∀ j, Continuous (r j)) ∧ (∀ j x, 0 ≤ r j x) ∧
      (∀ j, ∫ x, r j x ∂(m : Measure Z) = 1) ∧
      (∀ j, (m : Measure Z).withDensity (fun x => ENNReal.ofReal (r j x)) =
        (ν j : Measure Z)) ∧
      (m : Measure Z).withDensity (fun x => ENNReal.ofReal (entropyDensity μ m x)) =
        (μ : Measure Z) ∧
      Tendsto (fun j => ∫ x, |entropyDensity μ m x - r j x| ∂(m : Measure Z))
        atTop (𝓝 0) ∧
      Tendsto (fun j => relativeEntropy (ν j) m) atTop (𝓝 (relativeEntropy μ m))

end A056.OT.Spec
