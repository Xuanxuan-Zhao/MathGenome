import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C04_04

open SingleVariableAnalysis

/-- Taylor's formula using the continuous one-sided derivatives at x. -/
theorem FourVolumes.AN01.taylorLagrange (f : ℝ → ℝ) (n : ℕ) (x y : ℝ)
    (D : ℕ → ℝ → ℝ) (hxy : x ≠ y)
    (hD : ClosedDerivativeFamily n f (min x y) (max x y) D)
    (hd : ∀ t ∈ Set.uIoo x y, DifferentiableAt ℝ (iteratedDeriv n f) t) :
    ∃ ξ ∈ Set.uIoo x y,
      f y = (∑ j ∈ Finset.range (n + 1), D j x / (j.factorial : ℝ) * (y - x)^j) +
        iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ) * (y - x)^(n + 1) := by
  obtain ⟨ξ, hξ, h⟩ := lagrange_remainder f n x y D hxy hD hd
  refine ⟨ξ, hξ, ?_⟩
  rw [add_comm, div_mul_eq_mul_div]
  exact sub_eq_iff_eq_add.mp h
