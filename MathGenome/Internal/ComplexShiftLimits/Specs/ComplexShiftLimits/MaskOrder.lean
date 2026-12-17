import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest

open scoped BigOperators

namespace ComplexShiftLimits.MaskOrderSpec

/-- The exponent of a bad prime in the order of the pure mask ambiguity group.
Index (j) here corresponds to (s = j + 1) in the paper. -/
def maskPrimeExponent (p : Nat.Primes) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1),
    (k / (p.val ^ j * (p.val - 1)) - k / p.val ^ (j + 1))

abbrev maskPrimeExponentType := type_of% @maskPrimeExponent

open Classical in
def maskOrderStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase),
    (∀ p ∈ B, ¬ p.val ∣ (χ.level : ℕ)) →
    CosetTestSpec.ambiguityOrder B k χ w =
      ∏ p ∈ (ResidueSpec.primesThrough (k + 1)).filter (· ∈ B),
        p.val ^ maskPrimeExponent p k

def maskPrimeExponentVanishingStatement : Prop :=
  ∀ (p : Nat.Primes) (k : ℕ), k + 1 < p.val → maskPrimeExponent p k = 0

end ComplexShiftLimits.MaskOrderSpec
