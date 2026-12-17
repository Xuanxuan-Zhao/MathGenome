import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core

namespace ArithmeticShiftLaws.ForcedCostSpec

open CoreSpec

/-- A representation of the ordinary part, restricted to integers avoiding the exceptional primes. -/
def HasRepresentationAwayOfDimension (g : ℕ → ℂ) (S : Finset ℕ) (d : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A),
    Module.finrank ℂ A = d ∧ ∃ (V : ℕ → A) (L : A →ₗ[ℂ] ℂ),
      V 1 = 1 ∧
      (∀ m n : ℕ, 0 < m → 0 < n → Avoids m S → Avoids n S →
        m.Coprime n → V (m * n) = V m * V n) ∧
      ∀ n : ℕ, 0 < n → Avoids n S → g n = L (V n)

/-- Independent forced prime factors multiply the minimum dimension by one plus their number. -/
def forcedCostStatement : Prop :=
  ∀ (F g : ℕ → ℂ) (S : Finset ℕ) (w : ℕ → ℕ → ℂ) (d : ℕ),
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    IsPrimeSet S →
    (∀ p ∈ S, w p 0 = 0 ∧ ∃ e : ℕ, w p e ≠ 0) →
    (∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s S → Avoids v S →
      F (s * v) = g v * ∏ p ∈ S, w p (primeExponent p s)) →
    HasRepresentationAwayOfDimension g S d →
    (∃ a b : Fin d → ℕ+, Admissible a b ∧
      (∀ i, Avoids (a i : ℕ) S) ∧ (∀ j, Avoids (b j : ℕ) S) ∧
      (rectangleMatrix g a b).det ≠ 0) →
    minimumDimension F = (((S.card + 1) * d : ℕ) : ℕ∞)

end ArithmeticShiftLaws.ForcedCostSpec
