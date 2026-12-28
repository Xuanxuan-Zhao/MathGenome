import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch05.TaylorSmoothness

open D12Complex Filter Metric Asymptotics
open scoped Topology
namespace Specs.FourVolumeAnalysis.AN04.CutExpansion

/-- The value at the reciprocal origin is filled in by zero. -/
noncomputable def chart (G : ℂ → ℂ) (w s : ℂ) : ℂ :=
  if s = 0 then 0 else G (w + s⁻¹)

def expansion : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (δ : ℝ) (a : ℂ) (E : Set ℂ) (G : ℂ → ℂ),
    0 < δ → IsCompact E → E ⊆ closedBall a (2 * δ) →
    HolomorphicOn Eᶜ G → (∀ z ∈ Eᶜ, ‖G z‖ ≤ B / δ) →
    (fun z => G z - z⁻¹) =O[cocompact ℂ] (fun z : ℂ => (z⁻¹)^2) →
    let A := fun w => Taylor.coefficients (chart G w) 0 2
    (AnalyticAt ℂ (chart G 0) 0 ∧ Taylor.coefficients (chart G 0) 0 1 = 1) ∧
    ∀ w ∈ ball a (2 * δ),
      HolomorphicOn (ball 0 (1 / (5 * δ))) (chart G w) ∧
      Taylor.coefficients (chart G w) 0 1 = 1 ∧
      (∀ s ∈ ball (0 : ℂ) (1 / (10 * δ)),
        HasSum (fun n => Taylor.coefficients (chart G w) 0 n * s^n) (chart G w s)) ∧
      (∀ n : ℕ, ‖Taylor.coefficients (chart G w) 0 n‖ ≤ B / δ * (10 * δ)^n) ∧
      A w = A 0 - w ∧ ‖A w‖ ≤ 100 * B * δ ∧
      ∀ z : ℂ, 20 * δ ≤ ‖z - w‖ →
        ‖G z - (z - w)⁻¹ - A w * ((z - w)⁻¹)^2‖ ≤ C * δ^2 / ‖z - w‖^3 ∧
        ‖G z ^ 2 - ((z - w)⁻¹)^2‖ ≤ C * δ / ‖z - w‖^3

end Specs.FourVolumeAnalysis.AN04.CutExpansion
