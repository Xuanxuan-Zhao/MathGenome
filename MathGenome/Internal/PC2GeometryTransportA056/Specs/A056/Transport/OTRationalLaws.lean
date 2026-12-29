import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory Set
noncomputable section
namespace A056.OT

def rationalLaws {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (p : ℝ) (hp : 1 ≤ p) (D : Set X) : Set (Pp X p hp) :=
  {μ | ∃ (s : Finset D) (q : ↥s → ℚ), (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
    μ.law.toMeasure = ∑ i, ENNReal.ofReal (q i : ℝ) • Measure.dirac (i.val.val : X)}

def Spec.rationalLawsDense : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (p : ℝ) (hp : 1 ≤ p)
    (o : X) (D : Set X), D.Countable → Dense D → o ∈ D →
    (rationalLaws p hp D).Countable ∧
      ∀ μ : Pp X p hp, ∀ ε : ℝ, 0 < ε → ∃ ν ∈ rationalLaws p hp D, Wp μ ν < ε

end A056.OT
