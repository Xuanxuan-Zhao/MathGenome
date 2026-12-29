import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- AN-20, Example 2.1.3. Index the positive integers by j = n+1. -/
def escapingMoment : Prop :=
  ∀ (p : ℝ) (hp : 1 ≤ p), ∃ (μ : ℕ → Pp ℝ p hp) (δ : Pp ℝ p hp),
    (δ.law : Measure ℝ) = Measure.dirac 0 ∧
    (∀ n : ℕ, let j : ℝ := n + 1
      ((μ n).law : Measure ℝ) =
        ENNReal.ofReal (1 - j ^ (-p)) • Measure.dirac 0 +
        ENNReal.ofReal (j ^ (-p)) • Measure.dirac j) ∧
    Tendsto (fun n => (μ n).law) atTop (𝓝 δ.law) ∧
    (∀ n, Wp (μ n) δ = 1) ∧
    ¬ Tendsto (fun n => Wp (μ n) δ) atTop (𝓝 0)

end A056.OT.Spec
