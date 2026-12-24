import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base

noncomputable section

namespace Specs.YeChenExp.ExteriorArea

/-- The exterior area theorem. The sequence entry `b n` is the Laurent
coefficient of `w^(-(n+1))`, with the constant term given separately. -/
def areaExterior_type : Prop :=
  ∀ (G : ℂ → ℂ) (b₀ : ℂ) (b : ℕ → ℂ),
    Base.UnivalentOn {w : ℂ | 1 < ‖w‖} G →
    (∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀)) →
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖b n‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖b n‖ ^ 2) ≤ 1

end Specs.YeChenExp.ExteriorArea
