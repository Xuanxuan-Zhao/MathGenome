import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFPTests

open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace A056.OT.JKO.Spec

/-- Even pointwise narrow convergence suffices, by compactness of the step curves. -/
def limitPDE : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {m : Law n} {τ : ℕ → ℝ} {μ : ℕ → ℕ → Law n}
    {g : ℝ → ProbabilityMeasure (E n)},
    (∀ j, IsSequence V (τ j) m (μ j)) → Tendsto τ atTop (𝓝 0) →
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun j => (curve (τ j) (μ j) t).law) atTop (𝓝 (g t))) →
    (∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 ≤ t →
        (∫ x, φ x ∂(g t : Measure (E n))) - (∫ x, φ x ∂(g 0 : Measure (E n))) =
          ∫ s in (0 : ℝ)..t, ∫ x, fpGenerator V φ x ∂(g s : Measure (E n))) ∧
    IsFokkerPlanckSolution V m.law g

end A056.OT.JKO.Spec
