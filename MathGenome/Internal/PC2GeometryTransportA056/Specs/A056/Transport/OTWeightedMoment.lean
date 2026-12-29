import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTConfinement

open MeasureTheory
open scoped ContDiff
namespace A056.OT.Spec

/-- Compact test function estimate in D02-09. The linear growth bound on
the gradient of V is unnecessary for this step. -/
def weightedMoment : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, ContDiff ℝ 1 V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ⊤),
    let γ : Measure (E d) := gibbsLaw V h₀ hf
    ∃ C : ℝ, 0 < C ∧ ∀ h : E d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∫ x, ‖x‖ ^ 2 * h x ^ 2 ∂γ) ≤
        C * ((∫ x, h x ^ 2 ∂γ) + ∫ x, ‖gradient h x‖ ^ 2 ∂γ)

end A056.OT.Spec
