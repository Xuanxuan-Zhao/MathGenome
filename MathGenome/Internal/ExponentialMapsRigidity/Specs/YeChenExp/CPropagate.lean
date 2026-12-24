import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHistoryDef

open Filter Function
open scoped Topology

namespace Specs.YeChenExp.CPropagate

/-- Lemma 3.3, propagation of a second lag on the concentric half disk. -/
def propagate_second_lag_type : Prop :=
  ∀ (P : ℂ → ℂ) (x₀ : ℂ) (r : ℝ) (I D h : ℕ) (branch : ℕ → ℂ → ℂ),
    CHistoryDef.IsNormalizedInverseHistory P x₀ r (I + D) branch →
    0 < D →
    (∀ j ≤ I, branch (j + D) =ᶠ[𝓝 x₀] branch j ∘ branch D) →
    1 ≤ h → h ≤ I →
    (∀ z ∈ Base.disk x₀ r, ‖branch h z - z‖ ≤ r / 100) →
    (∀ z ∈ Base.disk x₀ r, ‖branch D z - z‖ ≤ r / 100) →
    ∀ j ≤ I + D - h,
      Set.EqOn (branch (j + h)) (branch j ∘ branch h) (Base.disk x₀ (r / 2))

end Specs.YeChenExp.CPropagate
