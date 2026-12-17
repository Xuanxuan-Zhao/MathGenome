import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoReadings

namespace ArithmeticShiftLaws.DTwoReadingsSpec

open OrdinaryV89 AffineCentreSpec AffineGroupsSpec
open AffineTwoReadingsSpec (forms)
open ComplexShiftLimits.Companion

noncomputable section
universe u

/-- With the two forms `(1,1)` and `(3,-2)`, the addresses are
`i + e` and `3*i - 2*e` and the arguments at centre `z` are
`z + e` and `3*z - 2*e`. -/
def addressesStatement : Prop := TwoReadingsSpec.addressesStatement

/-- Reading after the inverse dilation at the shifted centre gives
the reports at these same addresses in the original rows. -/
def reportsStatement : Prop := TwoReadingsSpec.reportsStatement

/-- Each address is in its recording interval and passes the count test
when the centre divisor is eligible and the division gate is on. -/
def recordedStatement : Prop := TwoReadingsSpec.recordedStatement

/-- All K prime factors of the centre divisor divide both arguments. -/
def factorsStatement : Prop := TwoReadingsSpec.factorsStatement

/-- Each gated extra slot contributes a prime from its assigned group.
These primes are distinct across both readings and avoid the centre,
so all arguments pass the K+h count test. -/
def gatedArgumentsStatement : Prop :=
  ∀ (repeatFirst : Bool) (P : Finset Nat.Primes) (K h : ℕ) (T₀ : ℝ)
    (partition : PrimePartition P 2 h) (e : ℕ+) (z : ProfiniteInt),
    e ∈ divisorSet P K T₀ →
    divisionGate partition (forms repeatFirst) e z = 1 →
    (∃ p : Fin 2 × Fin h → Nat.Primes, Function.Injective p ∧
      ∀ g, p g ∈ partition.groups g ∧ ¬ primeDivides (p g) z ∧
        primeDivides (p g) (affineValue (forms repeatFirst g.1) e z)) ∧
    ∀ l, K + h ≤ divisibilityCount P (affineValue (forms repeatFirst l) e z)

/-- The target residues are `-e` and `2e/3`, or `-e` in both
rows when the first form is repeated. Collisions occur exactly when
the prime divides the difference of the candidate divisors. -/
def residuesStatement : Prop := TwoReadingsSpec.residuesStatement

/-- The conditional two-candidate estimates apply within each assigned
group and across all groups, even when the first form is repeated. -/
def twoHitStatement : Prop := TwoReadingsSpec.twoHitStatement

/-- Both choices of readings have the weighted bad-centre bound
and the fixed-observable mixing limit under the cutoff-one prefix. -/
def samplingLawsStatement : Prop := TwoReadingsSpec.samplingLawsStatement.{u}

/-- At zero intercept, a prime larger than the slope that avoids the
centre also avoids the tested argument. -/
def zeroInterceptStatement : Prop := TwoReadingsSpec.zeroInterceptStatement

end

end ArithmeticShiftLaws.DTwoReadingsSpec
