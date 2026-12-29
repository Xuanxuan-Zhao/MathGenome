import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpLSC
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanLimits

open MeasureTheory Filter Topology
namespace A056.OT.Spec

/-- AN-20, Proposition 2.1.4, second assertion. Tightness includes every
coupling at each index, regardless of optimality. -/
def wpPlanStability : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
    {μ ν : ℕ → Pp X p hp} {a b : Pp X p hp},
    Tendsto (fun n => Wp (μ n) a) atTop (𝓝 0) →
    Tendsto (fun n => Wp (ν n) b) atTop (𝓝 0) →
    IsTightMeasureSet {((π : ProbabilityMeasure (X × X)) : Measure (X × X)) |
      π ∈ ⋃ n, couplings (μ n).law (ν n).law} ∧
    ∀ q : ℕ → ProbabilityMeasure (X × X), (∀ n, IsPowerOptimal (μ n) (ν n) (q n)) →
      ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {π : ProbabilityMeasure (X × X)},
        Tendsto (q ∘ φ) atTop (𝓝 π) → IsPowerOptimal a b π

end A056.OT.Spec
