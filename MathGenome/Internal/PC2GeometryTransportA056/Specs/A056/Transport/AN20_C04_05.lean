import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRationalLaws

namespace A056.OT.Spec

def wpPolish : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (p : ℝ) (hp : 1 ≤ p),
    ∃ m : MetricSpace (Pp X p hp), m.dist = Wp ∧
      CompleteSpace (Pp X p hp) ∧ TopologicalSpace.SeparableSpace (Pp X p hp) ∧
      ∃ D : Set X, D.Countable ∧ Dense D ∧ (rationalLaws p hp D).Countable ∧
        Dense (rationalLaws p hp D)

end A056.OT.Spec
