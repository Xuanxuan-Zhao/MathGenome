import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.DivisorWeights

noncomputable section

abbrev DivisorLaw := CodingWeightSpec.DivisorLaw
abbrev valuation := CodingWeightSpec.valuation
abbrev Cutoff := CodingWeightSpec.Cutoff
abbrev DivisorLaw.usesPrimes (π : DivisorLaw) (P : Finset Nat.Primes) : Prop :=
  CodingWeightSpec.DivisorLaw.usesPrimes π P
abbrev primesAbove := CodingWeightSpec.primesAbove

/-- Every fixed lower bound eventually applies to all primes used by the weights. -/
def primesEscape (P : ℕ → Finset Nat.Primes) : Prop :=
  ∀ R : ℕ, ∀ᶠ j in atTop, primesAbove (P j) R

abbrev quotient := CodingWeightSpec.quotient

/-- The finite divisor mixture, with each cutoff evaluated after division. -/
abbrev weight {P : Finset Nat.Primes} := @CodingWeightSpec.weight P

theorem divides_iff (a : ℕ+) (z : ProfiniteInt) :
    ProfiniteInt.Divides (a : ℕ) z ↔
      ∃ x : ProfiniteInt, ((a : ℕ) : ProfiniteInt) * x = z :=
  CodingWeight.divides_iff a z

@[simp] theorem quotient_mul (a : ℕ+) (x : ProfiniteInt) :
    quotient a (((a : ℕ) : ProfiniteInt) * x) = x :=
  CodingWeight.quotient_mul a x

theorem mul_quotient (a : ℕ+) (z : ProfiniteInt) (hz : ProfiniteInt.Divides (a : ℕ) z) :
    ((a : ℕ) : ProfiniteInt) * quotient a z = z :=
  CodingWeight.mul_quotient a z hz

theorem measurable_quotient (a : ℕ+) : Measurable (quotient a) :=
  CodingWeight.measurable_quotient a

theorem empty_primes :
    primesEscape (fun _ => ∅) ∧
      ∃ (π : DivisorLaw) (w : Cutoff ∅),
        π.mass = Finsupp.single 1 1 ∧ π.usesPrimes ∅ ∧
          (∀ z, w.toFun z = 1) ∧ ∀ z, weight π w z = 1 := by
  obtain ⟨habove, hweight⟩ := CodingWeight.empty_primes
  exact ⟨fun R => Eventually.of_forall fun _ => habove R, hweight⟩

end

end ComplexShiftLimits.Companion.DivisorWeights
