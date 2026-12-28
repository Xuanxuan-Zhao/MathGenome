import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Defs

open Filter Topology Asymptotics Bornology
namespace Specs.FourVolumeAnalysis.AN04.CutRoot

def cutRoot_type : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (δ : ℝ) (a b : ℂ) (E : Set ℂ),
    0 < δ → IsCompact E → IsConnected E → E ⊆ Metric.closedBall a (2 * δ) →
    a ∈ E → b ∈ E → ‖b - a‖ = 2 * δ →
    ∃ w G : ℂ → ℂ, DifferentiableOn ℂ w Eᶜ ∧
      (∀ z ∈ Eᶜ, w z ^ 2 = (z - a) / (z - b)) ∧
      Tendsto w (cobounded ℂ) (𝓝 1) ∧
      (∀ z, 6 * δ < ‖z - a‖ → 0 < (w z).re) ∧
      (∀ z ∈ Eᶜ, ‖z - a‖ ≤ 6 * δ → 1 / 4 ≤ ‖w z ^ 2 - 1‖) ∧
      (∀ z ∈ Eᶜ, 1 / 12 ≤ ‖w z + 1‖) ∧
      (∀ z, G z = 4 * (w z - 1) / ((b - a) * (w z + 1))) ∧
      DifferentiableOn ℂ G Eᶜ ∧ (∀ z ∈ Eᶜ, ‖G z‖ ≤ C₀ / δ) ∧
      (fun z => G z - 1 / z) =O[cobounded ℂ] (fun z : ℂ => 1 / z ^ 2)

end Specs.FourVolumeAnalysis.AN04.CutRoot
