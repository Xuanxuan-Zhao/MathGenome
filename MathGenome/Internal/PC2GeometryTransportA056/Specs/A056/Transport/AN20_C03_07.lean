import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData

open MeasureTheory Set
namespace A056.OT.Spec

/-- AN20-C03-07. Only the values on U matter. The continuous linear
functional D represents the x-gradient via Euclidean duality. -/
def compactTwist : Prop :=
  ∀ {d m : ℕ} {U X : Set (E d)} {Y : Set (E m)}
    [CompactSpace X] [CompactSpace Y] [Nonempty Y],
    IsOpen U → X ⊆ U →
    ∀ (c : E d × Y → ℝ) (D : E d × Y → E d →L[ℝ] ℝ),
    ContinuousOn c (U ×ˢ univ) → ContinuousOn D (U ×ˢ univ) →
    (∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => c (z,y)) (D (x,y)) x) →
    (∀ x : X, Function.Injective fun y : Y => D (x.val,y)) →
    ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    (μ : Measure X).map Subtype.val ≪ volume →
    let C : X × Y → EReal := fun z => c (z.1.val,z.2)
    ∃ (T : X → Y) (hT : Measurable T), IsTransportMap μ ν T ∧
      IsOptimalPlan C μ ν (graphLaw μ T hT) ∧
      ∀ π, IsOptimalPlan C μ ν π → π = graphLaw μ T hT

end A056.OT.Spec
