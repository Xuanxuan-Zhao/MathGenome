import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core

namespace ArithmeticShiftLaws.CommutingFamilySpec

open CoreSpec

/-- A unital commuting matrix realization on the positive integers avoiding
a finite prime set, with one linear observation for each supported factor. -/
def commutingFamilyStatement : Prop :=
  ∀ {F : ℕ → ℂ} {r : ℕ}, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    coprimeRank F = (r : ℕ∞) →
    ∃ (Q : Finset ℕ) (W : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ)),
      IsPrimeSet Q ∧ (∀ x y : W, x * y = y * x) ∧
      ∃ (T : ℕ → W) (forms : ℕ → W →ₗ[ℂ] ℂ),
        T 1 = 1 ∧
        (∀ u v : ℕ, 0 < u → 0 < v → Avoids u Q → Avoids v Q →
          u.Coprime v → T (u * v) = T u * T v) ∧
        ∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s Q → Avoids v Q →
          F (s * v) = forms s (T v)

end ArithmeticShiftLaws.CommutingFamilySpec
