import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivision
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingZeroEntropy
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.Coding.WeightsSpec

open OrdinaryV89
open CodingWeightSpec

universe u

/-- Nonnegativity, measurability, normalization and second moment of a divisor weight. -/
def weightPropertiesStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P),
    (∀ z, 0 ≤ weight π w z) ∧ Measurable (weight π w) ∧
    (∫ z, weight π w z ∂ProfiniteInt.haar) = (∫ z, w.toFun z ∂ProfiniteInt.haar) ∧
    (∫ z, w.toFun z ∂ProfiniteInt.haar) ≤ 1 ∧
    ∀ M : ℝ, (∀ z, weight π w z ≤ M) →
      (∫ z, weight π w z ^ 2 ∂ProfiniteInt.haar) ≤ M

def dilationStatement : Prop := CodingBoundsSpec.dilationStatement

def productStatement : Prop := CodingBoundsSpec.productStatement

/-- The point-mass divisor law with the constant-one cutoff gives the Haar
density of the divisibility class, including at modulus one. -/
def singleDivisorStatement : Prop :=
  ∀ e : ℕ+, letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
    ∃ (P : Finset Nat.Primes) (π : DivisorLaw) (w : Cutoff P),
      π.mass = Finsupp.single e 1 ∧ π.usesPrimes P ∧
      (∀ z, w.toFun z = 1) ∧
      (∀ z, weight π w z = (ApDivisionSpec.zeroClass (e : ℕ)).indicator
        (fun _ => ((e : ℕ) : ℝ)) z) ∧
      ProfiniteInt.haar (ApDivisionSpec.zeroClass (e : ℕ)) = ((e : ℕ) : ℝ≥0∞)⁻¹ ∧
      ProfiniteInt.haar.withDensity (fun z => ENNReal.ofReal (weight π w z)) =
        ProbabilityTheory.cond ProfiniteInt.haar (ApDivisionSpec.zeroClass (e : ℕ))

def letterPropertiesStatement : Prop := CodingObservableSpec.letterPropertiesStatement.{u}

def fullWordSeedsStatement : Prop := CodingZeroEntropy.Specs.FullWordSeeds.{u}

def hasSeedsOfSublinearEntropyStatement : Prop :=
  CodingZeroEntropy.Specs.HasSeedsOfSublinearEntropy.{u}

end ShiftLimits.Coding.WeightsSpec
