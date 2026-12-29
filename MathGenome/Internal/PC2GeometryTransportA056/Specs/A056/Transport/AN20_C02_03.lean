import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanLimits
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTValueLSC

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace A056.OT.Spec

/-- AN-20, Proposition 1.2.3. Tightness holds even for the union of all
coupling sets. The last two assertions use real bounded continuous costs. -/
def marginalStability.{u,v} : Prop :=
  tightCouplings.{u,v} ∧ couplingLimit.{u,v} ∧ kantorovich_le_liminf.{u,v} ∧
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    ∀ f : (X × Y) →ᵇ ℝ,
    let c := fun z => (f z : EReal)
    Tendsto (fun n => kantorovich c (μ n) (ν n)) atTop (𝓝 (kantorovich c a b)) ∧
    ∀ p : ℕ → ProbabilityMeasure (X × Y), (∀ n, IsOptimalPlan c (μ n) (ν n) (p n)) →
    ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {π : ProbabilityMeasure (X × Y)},
      Tendsto (p ∘ φ) atTop (𝓝 π) → IsOptimalPlan c a b π

end A056.OT.Spec
