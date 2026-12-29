import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_06

open MeasureTheory
namespace A056.OT.Spec

/-- For any optimal representatives, including the convex gradients supplied
by Brenier's theorem in the two directions. -/
def brenier_inverse : Prop :=
  ∀ {d : ℕ} {μ ν : ProbabilityMeasure (E d)},
    HasFiniteMoment 2 μ → HasFiniteMoment 2 ν →
    (μ : Measure (E d)) ≪ euclideanVolume d →
    (ν : Measure (E d)) ≪ euclideanVolume d →
    let c : E d × E d → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
    ∀ {T R : E d → E d} (hT : IsOptimalMap c μ ν T) (hR : IsOptimalMap c ν μ R),
      IsOptimalPlan c μ ν (graphLaw μ T hT.1.1) ∧
      IsOptimalPlan c ν μ (graphLaw ν R hR.1.1) ∧
      (graphLaw μ T hT.1.1).map Prod.swap = graphLaw ν R hR.1.1 ∧
      (∀ᵐ x ∂(μ : Measure (E d)), R (T x) = x) ∧
      (∀ᵐ y ∂(ν : Measure (E d)), T (R y) = y)

end A056.OT.Spec
