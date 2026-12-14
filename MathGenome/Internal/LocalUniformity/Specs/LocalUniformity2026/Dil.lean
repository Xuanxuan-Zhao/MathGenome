import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Filter.AtTopBot.Tendsto

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.DilSpec

noncomputable section

/-- Equation (9.1) on positive inputs, with the prime coefficients specified. -/
def ExactPrimeDilations (R : ℝ) (r a : ArithmeticSequence) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) ≤ R →
    ‖a p‖ ≤ 1 ∧ ∀ n : ℕ, 0 < n → r (p * n) = a p * r n

/-- The dilation part of the transfer hypotheses at scale X. -/
def DilationHypotheses (B X : ℝ) (r a : ArithmeticSequence) : Prop :=
  OneBounded r ∧ ExactPrimeDilations (Real.log X ^ (B + 1)) r a

/-- The two scales in the transfer criterion diverge, with H at most X. -/
def TransferAdmissible (X H : ℕ → ℝ) : Prop :=
  Tendsto X atTop atTop ∧ Tendsto H atTop atTop ∧
    ∀ᶠ j in atTop, ShortAdmissible (X j) (H j)

/-- The one-bound and prime identities eventually hold along the scale sequence.
The prime coefficients can vary with the remainder. -/
def DilationAlong (B : ℝ) (X : ℕ → ℝ) (r : ℕ → ArithmeticSequence) : Prop :=
  ∀ᶠ j in atTop, ∃ a : ArithmeticSequence, DilationHypotheses B (X j) (r j) a

/-- The multiplier for a positive integer d includes every occurrence of a prime in d. -/
def dilationCoefficient (a : ArithmeticSequence) (d : ℕ) : ℂ :=
  (d.primeFactorsList.map a).prod

/-- The sum over positive n up to the real endpoint Z with twist χ(n)n^(-iv). -/
def longTwistedSum (r : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (Z v : ℝ) : ℂ :=
  ∑ n ∈ initialSegment ⌊Z⌋₊, r n * characterTwist χ (-v) n

/-- One bound at scale X, simultaneous in Z, v, and characters of positive level Q. -/
def LongTwistBound (A C D κ K X : ℝ) (r : ArithmeticSequence) : Prop :=
  ∀ Z v : ℝ,
    X * Real.log X ^ (-D) ≤ Z → Z ≤ X * Real.log X ^ D → |v| ≤ X ^ A →
    ∀ (Q : ℕ) [NeZero Q], (Q : ℝ) ≤ Real.log X ^ C →
      ∀ χ : DirichletCharacter ℂ Q,
        ‖longTwistedSum r χ Z v‖ ≤ K * (Z * Real.log X ^ (-κ))

/-- A fixed saving exponent works for every fixed D, with a constant and
eventual threshold allowed to depend on D. -/
def LongCriterion (A C : ℝ) (X : ℕ → ℝ) (r : ℕ → ArithmeticSequence) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℝ, 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, LongTwistBound A C D κ K (X j) (r j)

def exactPrimeDilationsType := type_of% @ExactPrimeDilations
def dilationHypothesesType := type_of% @DilationHypotheses
def transferAdmissibleType := type_of% @TransferAdmissible
def dilationAlongType := type_of% @DilationAlong
def dilationCoefficientType := type_of% @dilationCoefficient
def longTwistedSumType := type_of% @longTwistedSum
def longTwistBoundType := type_of% @LongTwistBound
def longCriterionType := type_of% @LongCriterion

/-- Equation (9.1) extended to positive integers supported on the allowed primes. -/
def dilationOfProductStatement : Prop :=
  ∀ (R : ℝ) (r a : ArithmeticSequence) (d : ℕ),
    ExactPrimeDilations R r a → 0 < d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ R) →
    ‖dilationCoefficient a d‖ ≤ 1 ∧
      ∀ n : ℕ, 0 < n → r (d * n) = dilationCoefficient a d * r n

end

end LocalUniformity.DilSpec
