import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCentre
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OrdinaryV89.AffineMassSpec

open AffineCentreSpec

/-- Mertens' estimate for the centre prime window. -/
def reciprocalLimitStatement : Prop :=
  ∀ lam : ℝ, 0 < lam →
    Tendsto (fun Y => reciprocalSum (primeWindow lam Y)) atTop (𝓝 lam)

/-- Haar moments of the number of distinct primes dividing the sample. -/
def countMomentsStatement : Prop :=
  ∀ P : Finset Nat.Primes,
    (∫ z, (divisibilityCount P z : ℝ) ∂ProfiniteInt.haar) = reciprocalSum P ∧
    Var[fun z => (divisibilityCount P z : ℝ); ProfiniteInt.haar] ≤ reciprocalSum P

/-- After choosing the window parameter sufficiently large, both tails are small
for all sufficiently large real lower endpoints. -/
def twoTailsStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ L : ℝ, 10 < L ∧ ∀ lam : ℝ, L ≤ lam → ∀ᶠ Y in atTop,
      let P := primeWindow lam Y
      let b := cutoffCount lam
      ProfiniteInt.haar.real {z | divisibilityCount P z < 4} +
        ProfiniteInt.haar.real {z | b < divisibilityCount P z} < η / 10 ∧
      1 - η ≤ ∫ z, (cutoff P b).toFun z ∂ProfiniteInt.haar

/-- A multiplicative interval of ratio 5/4 retains the required reciprocal mass.
The lower-bound constant depends only on the fixed window parameter. -/
def intervalMassStatement : Prop :=
  ∀ lam : ℝ, 10 < lam → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y in atTop,
    let P := primeWindow lam Y
    let K := productLength Y
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      0 < reciprocalMass (divisorSet P K T₀) ∧
      c * reciprocalSum P ^ K / ((K.factorial : ℝ) * K * Real.log Y) ≤
        reciprocalMass (divisorSet P K T₀)

/-- Membership in the eligible divisor set is measurable and determined pointwise
by the window valuations, including zero local coordinates. -/
def eligibilityStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (K b : ℕ) (T₀ : ℝ),
    let E := divisorSet P K T₀
    (∀ e : ℕ+, MeasurableSet {z | e ∈ eligibleDivisors E P b z}) ∧
    ∀ z t : ProfiniteInt, (∀ p ∈ P, CodingWeightSpec.valuation p z =
      CodingWeightSpec.valuation p t) →
      eligibleDivisors E P b z = eligibleDivisors E P b t

/-- The pointwise counting and weight bounds, valid even at higher prime powers. -/
def centreCapStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (K b : ℕ) (T₀ : ℝ),
    let E := divisorSet P K T₀
    ∀ z : ProfiniteInt,
      (0 < eligibleCount E P b z → divisibilityCount P z ≤ K + b) ∧
      eligibleCount E P b z ≤ (K + b).choose K ∧
      centreWeight E P b z ∈ Set.Icc 0 (weightCap E K b)

/-- The source's reciprocal division law and its shared divisor weight. -/
def weightIntegralStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (K b : ℕ) (T₀ : ℝ)
    (hm : 0 < reciprocalMass (divisorSet P K T₀)),
    let E := divisorSet P K T₀
    let π := divisorLaw E hm
    let w := cutoff P b
    π.mass.support = E ∧ π.usesPrimes P ∧
    (∀ e ∈ E, π.mass e = 1 / (((e : ℕ) : ℝ) * reciprocalMass E)) ∧
    (∑ e ∈ E, π.mass e) = 1 ∧
    centreWeight E P b = CodingWeightSpec.weight π w ∧
    (∫ z, centreWeight E P b z ∂ProfiniteInt.haar) = ∫ z, w.toFun z ∂ProfiniteInt.haar

end OrdinaryV89.AffineMassSpec
