import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HeightExample
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ParityExample
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZPeriodic
import Mathlib.NumberTheory.PrimeCounting

open Filter
open scoped BigOperators

namespace LocalUniformity.SharpSpec

noncomputable section

/-- Threshold exponent in the example of bounded distance. -/
def alpha : ℝ := Real.exp (-(1 / 2 : ℝ))

def alphaType := ℝ

/-- Each prime factor is included with its multiplicity. -/
def primeSign (X : ℝ) (n : ℕ) : ℂ :=
  (n.primeFactorsList.map (fun p : ℕ => if (p : ℝ) ≤ X ^ alpha then 1 else -1)).prod

def primeSignType := ℝ → ArithmeticSequence

def largePrimes (X Z : ℝ) : Finset ℕ :=
  (primesUpTo Z).filter (fun p => X ^ alpha < (p : ℝ))

def primeMass (X Z : ℝ) : ℝ := ∑ p ∈ largePrimes X Z, (p : ℝ)⁻¹

def parityStatement : Prop :=
  ParityExampleSpec.multiplicativeStatement ∧
    ParityExampleSpec.linearCorrelationStatement ∧
    ParityExampleSpec.primitiveVanishingStatement ∧
    ParityExampleSpec.principalDetectionStatement ∧
    ParityExampleSpec.eulerFactorStatement

def heightStatement : Prop := HeightExampleSpec.heightExampleStatement

def primeSignStatement : Prop :=
  (∀ X : ℝ, OneBounded (primeSign X) ∧ CompletelyMultiplicative (primeSign X) ∧
    ∀ p : ℕ, p.Prime → primeSign X p = if (p : ℝ) ≤ X ^ alpha then 1 else -1) ∧
  (∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ 2 * X →
    primeSign X n = 1 - 2 * ∑ _p ∈ (largePrimes X (2 * X)).filter (· ∣ n), (1 : ℂ)) ∧
  Tendsto (fun X : ℝ => pretentiousDistanceSq (primeSign X) (fun _ => 1) X) atTop (nhds 1)

def characterMeanStatement : Prop :=
  ∀ Q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Z : ℝ, X ≤ Z → Z ≤ 2 * X →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ Q →
      ‖ZPeriodic.partialSum (fun n => primeSign X n * characterSequence χ n) Z -
        ZPeriodic.periodMean (characterSequence χ) q * (Z : ℂ) *
          (1 - 2 * (primeMass X Z : ℂ))‖ ≤
        K * (1 + (Nat.primeCounting ⌊2 * X⌋₊ : ℝ))

/-- The unweighted character sums are uniformly smaller than the dyadic scale. -/
def characterMeanVanishingStatement : Prop :=
  ∀ (Q : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ Q →
      ∀ Z : ℝ, X ≤ Z → Z ≤ 2 * X →
        ‖ZPeriodic.partialSum (fun n => primeSign X n * characterSequence χ n) Z‖ ≤ δ * X

def dyadicVanishingStatement : Prop :=
  ∀ (Q : ℕ) (C : ℝ), 1 ≤ Q → 1 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ Q →
        ∀ τ : ℝ, |τ| ≤ C →
          ‖(∑ n ∈ ParityExampleSpec.samples X X,
              primeSign X n * conjugate (characterSequence χ n) * archimedeanTwist (-τ) n) /
              (X : ℂ)‖ < ε

end
end LocalUniformity.SharpSpec
