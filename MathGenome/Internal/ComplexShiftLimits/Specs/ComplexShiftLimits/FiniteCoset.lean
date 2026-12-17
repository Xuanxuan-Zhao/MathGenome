import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CandidateBounds

namespace ComplexShiftLimits.FiniteCosetSpec

open ShiftSpec (Path Phase)
open ResidueSpec (ModelCharacter)
open CosetTestSpec TopCoordinatesSpec

/-- The same ratio tested modulo a multiple of the comparison modulus.
Only the unit and displacement conditions use the additional prime factors. -/
def enlargedComparisonCandidates (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter)
    (w₁ w₂ : Phase) (M : ℕ+) : Set (ZMod (M : ℕ) × Path Circle) :=
  {c | IsAllowedDisplacement M c.1 ∧ IsPhasePolynomial k c.2 ∧
    ∀ n : ℤ, IsUnit (n : ZMod (M : ℕ)) →
      c.2 n = comparisonRatio B k χ₁ χ₂ w₁ w₂ (ZMod.cast c.1) n}

def comparisonCandidatesEnlargeStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (M : ℕ+),
    let L := comparisonModulus B k χ₁ χ₂
    (L : ℕ) ∣ (M : ℕ) →
    (∀ p : Nat.Primes, p.val ∣ (M : ℕ) → ¬ p.val ∣ (L : ℕ) → k + 2 < p.val) →
    (fun c : ZMod (M : ℕ) × Path Circle => (ZMod.cast c.1, c.2)) ''
      enlargedComparisonCandidates B k χ₁ χ₂ w₁ w₂ M =
      comparisonCandidates B k χ₁ χ₂ w₁ w₂

def comparisonCompositionStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ χ₃ : ModelCharacter) (w₁ w₂ w₃ : Phase),
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) →
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₂ w₂ p = LocalPairsSpec.localPhasePair χ₃ w₃ p) →
    ∀ x ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂,
    ∀ y ∈ comparisonPhases B k χ₂ χ₃ w₂ w₃,
      x * y ∈ comparisonPhases B k χ₁ χ₃ w₁ w₃

def comparisonInverseStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (x : Circle),
    x⁻¹ ∈ comparisonPhases B k χ₂ χ₁ w₂ w₁ ↔ x ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂

def comparisonSelfSubgroupStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) (w : Phase),
    ∃ H : Subgroup Circle,
      (H : Set Circle) = comparisonPhases B k χ χ w w ∧ (H : Set Circle).Finite

def comparisonCosetStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    (∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p) →
    ∀ t ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂,
      comparisonPhases B k χ₁ χ₁ w₁ w₁ = comparisonPhases B k χ₂ χ₂ w₂ w₂ ∧
      comparisonPhases B k χ₁ χ₂ w₁ w₂ =
        (fun x => t * x) '' comparisonPhases B k χ₁ χ₁ w₁ w₁

end ComplexShiftLimits.FiniteCosetSpec
