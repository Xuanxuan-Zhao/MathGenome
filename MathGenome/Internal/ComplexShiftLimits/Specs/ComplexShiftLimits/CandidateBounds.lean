import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Periodic

namespace ComplexShiftLimits.CandidateBoundsSpec

open ShiftSpec TopCoordinatesSpec CosetTestSpec
open ResidueSpec (ModelCharacter)

def coefficientBoundStatement : Prop :=
  ∀ (L : ℕ+) (k : ℕ) (Q : Path Circle),
    IsPhasePolynomial k Q →
    (∀ n : ℤ, Q (1 + n * (L : ℕ)) = Q 1) →
    (∀ j : Fin (k + 1), 0 < j.val →
      iteratedPhaseDifference j.val Q 1 ^ ((L : ℕ) ^ (k * (k + 1) / 2)) = 1) ∧
    (0 < k → leadingDifference k Q ^ ((L : ℕ) ^ k) = 1)

def binomialPeriodStatement : Prop :=
  ∀ (k D : ℕ) (A : Fin (k + 1) → Circle),
    (∀ j, 0 < j.val → A j ^ D = 1) →
    Function.Periodic (binomialPhase A) ((D * k.factorial : ℕ) : ℤ)

def candidateFiniteTestStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    let L := comparisonModulus B k χ₁ χ₂
    let D := (L : ℕ) ^ (k * (k + 1) / 2)
    let M := (L : ℕ).lcm (D * k.factorial)
    ∀ (a : ZMod (L : ℕ)) (Q : Path Circle),
      (a, Q) ∈ comparisonCandidates B k χ₁ χ₂ w₁ w₂ ↔
        IsAllowedDisplacement L a ∧
        ∃ A : Fin (k + 1) → Circle,
          Q = (fun n => binomialPhase A (n - 1)) ∧
          A 0 = comparisonRatio B k χ₁ χ₂ w₁ w₂ a 1 ∧
          (∀ j, 0 < j.val → A j ^ D = 1) ∧
          ∀ n : Fin M, IsUnit (n.val : ZMod (L : ℕ)) →
            binomialPhase A ((n.val : ℤ) - 1) =
              comparisonRatio B k χ₁ χ₂ w₁ w₂ a n.val

def candidateTopOrderStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    0 < k → ∀ t ∈ comparisonPhases B k χ₁ χ₂ w₁ w₂,
      t ^ ((comparisonModulus B k χ₁ χ₂ : ℕ) ^ k) = 1

def comparisonCandidatesFiniteStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    (comparisonCandidates B k χ₁ χ₂ w₁ w₂).Finite

def comparisonPhasesFiniteStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    (comparisonPhases B k χ₁ χ₂ w₁ w₂).Finite

def candidateDegreeZeroStatement : Prop :=
  ∀ (B : Set Nat.Primes) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase),
    let L := comparisonModulus B 0 χ₁ χ₂
    ∀ (a : ZMod (L : ℕ)) (Q : Path Circle),
      (a, Q) ∈ comparisonCandidates B 0 χ₁ χ₂ w₁ w₂ ↔
        IsAllowedDisplacement L a ∧
        Q = (fun _ => comparisonRatio B 0 χ₁ χ₂ w₁ w₂ a 1) ∧
        ∀ x : ZMod (L : ℕ), IsUnit x →
          comparisonRatio B 0 χ₁ χ₂ w₁ w₂ a x = comparisonRatio B 0 χ₁ χ₂ w₁ w₂ a 1

end ComplexShiftLimits.CandidateBoundsSpec
