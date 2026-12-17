import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueFourier

open MeasureTheory

namespace ComplexShiftLimits.PeriodicDifferenceSpec

/-- The multiplicative forward difference under translation by the integer step. -/
noncomputable def difference (p : Nat.Primes) (L : ℕ)
    (H : OrdinaryV89.PrimeIntegers p → Circle) : OrdinaryV89.PrimeIntegers p → Circle :=
  fun y => H (y + L) / H y

abbrev differenceType := type_of% @difference

/-- A constant higher difference for a step prime to (p) forces finite residue dependence. -/
def finitePeriodStatement : Prop :=
  ∀ (p : Nat.Primes) (L k : ℕ), ¬ p.val ∣ L →
    ∀ H : OrdinaryV89.PrimeIntegers p → Circle,
      AEMeasurable H (LocalUniformity.Compatible.haar p.val) →
      (∃ c : Circle, (difference p L)^[k + 1] H =ᵐ[LocalUniformity.Compatible.haar p.val]
        fun _ => c) →
      ∃ (e : ℕ) (g : ZMod (p.val ^ e) → Circle),
        H =ᵐ[LocalUniformity.Compatible.haar p.val]
          fun y => g (LocalUniformity.Compatible.residue p.val e y)

end ComplexShiftLimits.PeriodicDifferenceSpec
