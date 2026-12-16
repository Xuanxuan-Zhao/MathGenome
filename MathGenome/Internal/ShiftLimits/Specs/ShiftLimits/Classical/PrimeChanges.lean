import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Six
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped BigOperators

namespace ShiftLimits.Classical.PrimeChangesSpec

open OrdinaryV89

universe v

def inductionBoundStatement : Prop :=
  ∀ {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (χ : DirichletCharacter ℂ d) (b : ArithmeticSequence), OneBounded b →
    ∀ t X : ℝ,
      |pretentiousDistanceSq b (characterTwist (DirichletCharacter.changeLevel hdq χ) t) X -
        pretentiousDistanceSq b (characterTwist χ t) X| ≤
        ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹

def primitiveTestStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    (D b ↔ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      Tendsto (minimumDistanceSq b χ 1) atTop atTop)

/-- The squared distances change by at most twice the reciprocal mass of the exceptional primes. -/
def distanceBoundStatement : Prop :=
  ∀ (b c : ArithmeticSequence), OneBounded b → OneBounded c →
    ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
      Summable (S.indicator (fun p : ℕ => (p : ℝ)⁻¹)) →
      (∀ p : ℕ, p.Prime → p ∉ S → b p = c p) →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t X : ℝ),
        |pretentiousDistanceSq b (characterTwist χ t) X -
          pretentiousDistanceSq c (characterTwist χ t) X| ≤
          2 * ∑' p : ℕ, S.indicator (fun k : ℕ => (k : ℝ)⁻¹) p

/-- Componentwise equivalence of the six tests for two arithmetic sequences. -/
def SameSixTests (b c : ArithmeticSequence) : Prop :=
  (D b ↔ D c) ∧ (U b ↔ U c) ∧ (C b ↔ C c) ∧
    (O.{v} b ↔ O.{v} c) ∧ (M.{v} b ↔ M.{v} c) ∧ (E b ↔ E c)

def sameTestsStatement : Prop :=
  ∀ (b c : ArithmeticSequence), OneBounded b → OneBounded c →
    Multiplicative b → Multiplicative c →
    ∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) →
      Summable (S.indicator (fun p : ℕ => (p : ℝ)⁻¹)) →
      (∀ p : ℕ, p.Prime → p ∉ S → b p = c p) →
      SameSixTests.{v} b c

def liouvilleMoebiusSameTestsStatement : Prop :=
  SameSixTests.{v} liouville moebius

def liouvilleMoebiusDifferOnMultiplesOfFourStatement : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → liouville n ≠ moebius n

open _root_.Classical in
/-- The disagreement set of Liouville and Möbius has lower natural density at least one quarter. -/
def liouvilleMoebiusDisagreementDensityStatement : Prop :=
  (1 / 4 : ℝ) ≤ liminf
    (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => liouville n ≠ moebius n)).card : ℝ) / N)
    atTop

end ShiftLimits.Classical.PrimeChangesSpec
