import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData

open MeasureTheory
namespace A056.OT.Spec

/-- A coupling concentrated on a closed relation with at most one point
in almost every vertical section is induced by a Borel transport map. -/
def graphLaw_of_singletonFibers : Prop :=
  ∀ {d m : ℕ} {X : Set (E d)} {Y : Set (E m)},
    IsCompact X → IsCompact Y →
    ∀ {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
      {π : ProbabilityMeasure (X × Y)}, π ∈ couplings μ ν →
    ∀ {R : Set (X × Y)}, IsClosed R → (π : Measure (X × Y)) R = 1 →
    (∀ᵐ x ∂(μ : Measure X), Set.Subsingleton {y : Y | (x, y) ∈ R}) →
    ∃ (T : X → Y) (hT : Measurable T), π = graphLaw μ T hT ∧ IsTransportMap μ ν T

end A056.OT.Spec
