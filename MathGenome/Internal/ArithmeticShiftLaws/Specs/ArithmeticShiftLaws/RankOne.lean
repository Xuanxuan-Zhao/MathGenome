import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ForcedCost
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeSpaces

open scoped BigOperators

namespace ArithmeticShiftLaws.RankOneSpec

open CoreSpec PrimePartsSpec PrimeSpacesSpec

/-- The prime-by-prime decomposition of a nonzero function of coprime rank one. -/
def rankOneFactorizationStatement : Prop :=
  ∀ (F : ℕ → ℂ) (S : Finset ℕ),
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F = 1 →
    (∀ p, p ∈ S ↔ ForcedPrime F p) →
    ∃ (e : ℕ → ℕ) (c w : ℕ → ℕ → ℂ),
      (∀ p, p.Prime → p ∉ S →
        c p 0 = 1 ∧ ∀ ν, primeSlice F p ν = c p ν • primeSlice F p 0) ∧
      (∀ p ∈ S, 0 < e p ∧ primeSlice F p (e p) ≠ 0 ∧
        w p 0 = 0 ∧ w p (e p) = 1 ∧
        ∀ ν, primeSlice F p ν = w p ν • primeSlice F p (e p)) ∧
      let C := F (∏ p ∈ S, p ^ e p)
      let g := fun v => C * primePowerProduct ∅ c v
      C ≠ 0 ∧
      (∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s S → Avoids v S →
        F (s * v) = g v * ∏ p ∈ S, w p (primeExponent p s)) ∧
      ForcedCostSpec.HasRepresentationAwayOfDimension g S 1 ∧
      (∃ a b : Fin 1 → ℕ+, Admissible a b ∧
        (∀ i, Avoids (a i : ℕ) S) ∧ (∀ j, Avoids (b j : ℕ) S) ∧
        (rectangleMatrix g a b).det ≠ 0)

/-- The exact minimum dimension in coprime rank one. -/
def minimumDimensionOfRankOneStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F = 1 →
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ ForcedPrime F p) ∧
      minimumDimension F = (S.card : ℕ∞) + 1

end ArithmeticShiftLaws.RankOneSpec
