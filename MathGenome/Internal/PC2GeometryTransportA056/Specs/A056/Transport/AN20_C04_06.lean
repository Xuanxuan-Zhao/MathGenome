import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory
namespace A056.OT.Spec

/-- AN-20, Theorem 2.1.6. Both suprema are real least upper bounds. -/
def kantorovichRubinstein : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ ν : Pp X 1 le_rfl),
    let J := fun h : X → ℝ =>
      (∫ x, h x ∂(μ.law : Measure X)) - (∫ x, h x ∂(ν.law : Measure X))
    IsLUB {r | ∃ h : X → ℝ, LipschitzWith 1 h ∧ J h = r} (Wp μ ν) ∧
    IsLUB {r | ∃ h : X → ℝ, LipschitzWith 1 h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧ J h = r}
      (Wp μ ν) ∧
    ∃ h : X → ℝ, LipschitzWith 1 h ∧ J h = Wp μ ν

end A056.OT.Spec
