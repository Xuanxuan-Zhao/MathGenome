import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BandDetection

open scoped BigOperators ENNReal InnerProductSpace

namespace ArithmeticShiftLaws.BinConcentrationSpec

open BalancedColour.Specs BinExperimentSpec BandDetectionSpec

/-- A small-ball bound in any one balanced colour gives a bounded logarithmic
slope and a clipped-square bound over all retained primes. The discrepancy
bounds can be fixed with the dimension and number of colours, and balanced
splits with those bounds exist for each choice of the data. -/
def binConcentrationStatement : Prop :=
  ∀ (d k : ℕ), 0 < d → 0 < k →
    ∃ (A : ℝ) (K : ℝ → ℝ), 0 < A ∧ (∀ T, 0 < K T) ∧
      ∀ (α R δ : ℝ), 0 < α → α < 1 / 4 → 0 < δ →
      ∀ (w : ℝ → ℝ), IsBinWindow w →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N → ∀ (D : Finset ℕ),
          (∀ p ∈ D, p.Prime ∧ p ≤ N) → bandMass D ≤ R →
          ∀ (labels : ℕ → EuclideanSpace ℝ (Fin d)),
            let P := primePool N α D
            let a (p : P) (j : Fin d) := labels p.val j
            (∃ colour : P → Fin k, IsBalanced a colour A K) ∧
              ∀ (colour : P → Fin k), IsBalanced a colour A K →
                ∀ (i : Fin k) (u : EuclideanSpace ℝ (Fin d)) (η : ℝ), 0 < η →
                let F (m : ℕ) := primeContribution P labels m
                ENNReal.ofReal δ ≤
                  (∑' q : ℕ × ℤ × ℕ,
                    if |⟪u, F q.1 - F q.2.2⟫_ℝ| ≤ η then
                      binJoint (colourPrimes colour i) w q.1 q.2.1 q.2.2
                    else 0) →
                ∃ c : ℝ, |c| ≤ C * η ∧
                  (∑ p ∈ P, min 1 (|⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / η ^ 2) /
                    (p : ℝ)) ≤ C

end ArithmeticShiftLaws.BinConcentrationSpec
