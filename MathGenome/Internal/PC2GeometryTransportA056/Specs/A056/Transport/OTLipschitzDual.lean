import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDual

open MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
namespace A056.OT

/-- AN-20, bounded Lipschitz case of 1.2.5. The truncated modulus also
implies the ordinary Lipschitz bound. -/
def Spec.lipschitzDual : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ) (L ε : ℝ),
    0 ≤ L → 0 < ε → (∃ B, ∀ z, |c z| ≤ B) →
    (∀ z t, |c z - c t| ≤ L * (min 1 (dist z.1 t.1) + min 1 (dist z.2 t.2))) →
    ∃ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ),
      DualFeasible (fun z => (c z : EReal)) f g ∧
      (∀ x u, |f x - f u| ≤ L * min 1 (dist x u)) ∧
      (∀ y v, |g y - g v| ≤ L * min 1 (dist y v)) ∧
      kantorovich (fun z => (c z : EReal)) μ ν ≤ ((dualObjective μ ν f g + ε : ℝ) : EReal)

end A056.OT
