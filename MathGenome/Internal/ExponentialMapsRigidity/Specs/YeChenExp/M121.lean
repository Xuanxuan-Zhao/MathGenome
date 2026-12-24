import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing
import Mathlib.Topology.ClusterPt

open Filter MeasureTheory Set
open scoped Function

namespace Specs.YeChenExp.M121

/-- Proposition 12.1, with the hypotheses of (6.1) before singular recurrence
has been deduced. Almost every orbit carrying the field approaches zero
along a subsequence and avoids every pullback of each fixed closed forward
invariant set that omits zero. -/
def accumulation_at_zero_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), Standing.Standing_value c μ →
    (∀ᵐ x ∂Base.planeArea, ‖μ x‖ = 1 →
      MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (Exp.f c)^[n] x)) ∧
    ∀ Γ : Set ℂ, IsClosed Γ → MapsTo (Exp.f c) Γ Γ → 0 ∉ Γ →
      ∀ᵐ x ∂Base.planeArea, ‖μ x‖ = 1 →
        ∀ n : ℕ, x ∉ ((Exp.f c)^[n]) ⁻¹' Γ

end Specs.YeChenExp.M121
