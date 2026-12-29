import MathGenome.SingleVariableAnalysis.Taylor

open SingleVariableAnalysis

def Specs.FourVolumes.AN01.taylorLagrange : Prop :=
  ∀ (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) (D : ℕ → ℝ → ℝ),
    x ≠ y →
    ClosedDerivativeFamily n f (min x y) (max x y) D →
    (∀ t ∈ Set.uIoo x y, DifferentiableAt ℝ (iteratedDeriv n f) t) →
    ∃ ξ ∈ Set.uIoo x y,
      f y = (∑ j ∈ Finset.range (n + 1), D j x / (j.factorial : ℝ) * (y - x)^j) +
        iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ) * (y - x)^(n + 1)
