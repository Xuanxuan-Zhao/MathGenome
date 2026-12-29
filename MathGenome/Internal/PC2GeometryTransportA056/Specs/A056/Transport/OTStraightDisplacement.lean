import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation

open MeasureTheory
namespace A056.OT.Spec

/-- The specified optimal law gives a curve in the finite-moment carrier. -/
def straightDisplacement : Prop :=
  ∀ {d : ℕ} {p : ℝ} {hp : 1 ≤ p} (μ ν : Pp (E d) p hp)
    (π : ProbabilityMeasure (E d × E d)), IsPowerOptimal μ ν π →
    ∃ γ : unitInterval → Pp (E d) p hp,
      (∀ t, (γ t).law = interpolationLaw π t) ∧ IsWpGeodesicFrom μ ν γ

end A056.OT.Spec
