import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCount
import Mathlib.Topology.Order.Real

open Filter
open scoped Topology

namespace Specs.YeChenExp.MEndpointReturnMultiplicity

open CPuzzleDef CHeightDef CEnergyDef CCount CHistoryDef

/-- Positive energy on admissible intervals of base depth zero, with initial
central radius small relative to the modulus bound, forces divergence of the
short-interval count for each fixed positive window parameter. -/
def endpointReturnMultiplicity_type : Prop :=
  ∀ (l : Filter ℕ) (lam : ℂ) (Γ : Set ℂ) (z : ℕ → ℂ) (n a b : ℕ → ℕ) (δ : ℝ),
    (∀ᶠ k in l, EnergyInterval lam Γ (z k) (n k) 0 (a k) (b k) δ ∧
      PuzzlePieceDefined lam Γ (a k) 0) →
    Tendsto (fun k => centralRadius lam Γ (a k) / δ) l (𝓝 0) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k in l, c ≤ intervalEnergy lam Γ (z k) (n k) 0 (a k) (b k)) →
    ∀ η : ℝ, 0 < η → Tendsto
      (fun k => shortIntervalMultiplicity η 0 (activeIntervalLags lam Γ (z k) (n k) 0 (a k) (b k))
        (lagPoint lam (z k) (n k)) (lagRadius lam Γ (z k) (n k) 0)) l atTop

end Specs.YeChenExp.MEndpointReturnMultiplicity
