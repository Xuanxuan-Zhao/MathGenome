import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedDensity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeightedMoment

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace A056.OT.Spec

/-- D02-09, valid for every approximating sequence supplied by weighted density.
The growth assumption on ∇V is only needed later. -/
def weightedLimit : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, ContDiff ℝ 1 V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ⊤),
    let γ : Measure (E d) := gibbsLaw V h₀ hf
    ∀ (g : E d → ℝ) (G : E d → E d), WeakGradientL2Loc g G →
    (∫ x, g x ^ 2 ∂γ) = 1 → MemLp G 2 γ →
    MemLp (fun x => ‖x‖ * g x) 2 γ ∧
    (∀ u : ℕ → E d → ℝ, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) →
      Tendsto (fun n => eLpNorm (u n - g) 2 γ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (gradient (u n) - G) 2 γ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => ‖x‖ * u n x - ‖x‖ * g x) 2 γ)
        atTop (𝓝 0)) ∧
    ∃ μ : ProbabilityMeasure (E d),
      (μ : Measure (E d)) = γ.withDensity (fun x => ENNReal.ofReal (g x ^ 2)) ∧
      HasFiniteMoment 2 μ

end A056.OT.Spec
