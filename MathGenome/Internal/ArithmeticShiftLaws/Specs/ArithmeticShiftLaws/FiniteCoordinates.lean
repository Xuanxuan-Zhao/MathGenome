import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeSpaces

namespace ArithmeticShiftLaws.FiniteCoordinatesSpec

open CoreSpec PrimeSpacesSpec
open scoped BigOperators

/-- The algebra for the prime-to-`Q` arguments and the linear forms for the
`Q`-supported arguments yield a representation with the product dimension bound. -/
def finiteExceptionalCoordinatesStatement : Prop :=
  ∀ (F : ℕ → ℂ) (r : ℕ) (Q : Finset ℕ) (W : Type)
    [CommRing W] [Algebra ℂ W] [FiniteDimensional ℂ W],
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    coprimeRank F ≤ (r : ℕ∞) →
    IsPrimeSet Q →
    ∀ (T : ℕ → W) (forms : ℕ → W →ₗ[ℂ] ℂ),
      T 1 = 1 →
      (∀ m n : ℕ, 0 < m → 0 < n → Avoids m Q → Avoids n Q →
        m.Coprime n → T (m * n) = T m * T n) →
      (∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s Q → Avoids v Q →
        F (s * v) = forms s (T v)) →
      ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank ℂ W *
        ∏ p ∈ Q, Module.finrank ℂ (PrimeSpace F p) ∧ HasRepresentationOfDimension F k

end ArithmeticShiftLaws.FiniteCoordinatesSpec
