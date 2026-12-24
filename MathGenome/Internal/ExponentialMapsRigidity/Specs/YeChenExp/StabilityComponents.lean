import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaStability

open Function

namespace Specs.YeChenExp.StabilityComponents

/-- Every Julia-stability component has a common least period of attraction
for the additive exponential family. -/
def stability_components_hyperbolic_type : Prop :=
  ∀ c₀ ∈ JuliaStability.additiveStabilityLocus,
    ∃ p : ℕ, 0 < p ∧
      ∀ c ∈ connectedComponentIn JuliaStability.additiveStabilityLocus c₀,
        ∃ z : ℂ, (ParameterModels.additiveExp c)^[p] z = z ∧
          (∀ j : ℕ, 0 < j → j < p → (ParameterModels.additiveExp c)^[j] z ≠ z) ∧
          ‖deriv ((ParameterModels.additiveExp c)^[p]) z‖ < 1

end Specs.YeChenExp.StabilityComponents
