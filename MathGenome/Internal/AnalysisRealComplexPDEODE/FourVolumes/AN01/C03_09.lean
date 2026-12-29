import MathGenome.SingleVariableAnalysis.Continuity

open scoped Topology

universe u

/-- The contraction principle with both bounds for each exact orbit (AN01-C03-09). -/
theorem FourVolumes.AN01.contractionPrinciple
    {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → X) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hT : ∀ a b, dist (T a) (T b) ≤ q * dist a b) :
    ∃ p : X, T p = p ∧ (∀ r : X, T r = r → r = p) ∧
      ∀ x : ℕ → X, (∀ n, x (n + 1) = T (x n)) →
        Filter.Tendsto x Filter.atTop (𝓝 p) ∧
        ∀ n : ℕ,
          dist (x n) p ≤ q ^ n * dist (x 1) (x 0) / (1 - q) ∧
          dist (x n) p ≤ dist (x (n + 1)) (x n) / (1 - q) := by
  simpa only [div_mul_eq_mul_div] using
    SingleVariableAnalysis.contraction_orbit T q hq₀ hq₁ hT
