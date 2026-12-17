import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorGates

open Filter MeasureTheory ProbabilityTheory OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.EligibleCountSpec

open AffineCentreSpec AffineGatesSpec

/-- Mean and variance of the number of window primes dividing a Haar sample.
This holds for every finite prime set. -/
def countMoments : Prop :=
  ∀ P : Finset Nat.Primes,
    (∫ z, (divisibilityCount P z : ℝ) ∂ProfiniteInt.haar) = reciprocalSum P ∧
    Var[fun z => (divisibilityCount P z : ℝ); ProfiniteInt.haar] ≤ reciprocalSum P

/-- The centre-interval mass lower bound, with a constant depending only on the fixed
window parameter. The interval itself may depend on the lower endpoint. -/
def intervalMass : Prop :=
  ∀ lam : ℝ, 10 < lam →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∃ T₀ : ℝ, intervalMassBound c lam Y T₀

/-- The reciprocal law, valuation test, integral identity, and pointwise bound
for the centre weight on an interval of positive reciprocal mass. -/
def centreData : Prop :=
  ∀ (P : Finset Nat.Primes) (K b : ℕ) (T₀ : ℝ)
    (hm : 0 < reciprocalMass (divisorSet P K T₀)),
    let E := divisorSet P K T₀
    let π₀ := divisorLaw E hm
    let w := cutoff P b
    let N₀ := eligibleCount E P b
    let ρ := centreWeight E P b
    let M₀ := weightCap E K b
    π₀.mass.support = E ∧
    (∀ e ∈ E, π₀.mass e = 1 / (((e : ℕ) : ℝ) * reciprocalMass E)) ∧
    (∑ e ∈ E, π₀.mass e) = 1 ∧
    π₀.usesPrimes P ∧
    (∀ z, w.toFun z = if divisibilityCount P z ≤ b then 1 else 0) ∧
    (∀ (e : ℕ+) (z : ProfiniteInt),
      letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
      e ∈ eligibleDivisors E P b z ↔
        e ∈ E ∧ ProfiniteInt.Divides (e : ℕ) z ∧
          divisibilityCount P (CodingWeightSpec.quotient e z) ≤ b) ∧
    (∀ e : ℕ+, MeasurableSet {z | e ∈ eligibleDivisors E P b z}) ∧
    (∀ z t, (∀ p ∈ P, CodingWeightSpec.valuation p z = CodingWeightSpec.valuation p t) →
      eligibleDivisors E P b z = eligibleDivisors E P b t) ∧
    ρ = CodingWeightSpec.weight π₀ w ∧
    (∫ z, ρ z ∂ProfiniteInt.haar) = ∫ z, w.toFun z ∂ProfiniteInt.haar ∧
    1 ≤ M₀ ∧
    (∀ z, (0 < N₀ z → divisibilityCount P z ≤ K + b) ∧
      N₀ z ≤ (K + b).choose K ∧ ρ z ∈ Set.Icc 0 M₀)

/-- The factorial upper tail and the bound relative to the interval's
reciprocal mass. The latter is uniform in the interval at fixed c, λ and j. -/
def tailBounds : Prop :=
  (∀ (P : Finset Nat.Primes) (n : ℕ),
    countTail P n ≤ reciprocalSum P ^ n / (n.factorial : ℝ)) ∧
  (∀ (lam c : ℝ), 10 < lam → 0 < c → ∀ j : ℕ, 0 < j →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ T₀ : ℝ, intervalMassBound c lam Y T₀ →
      let P := primeWindow lam Y
      let K := productLength Y
      countTail P (K + j) / reciprocalMass (divisorSet P K T₀) ≤
        C * ((K : ℝ) ^ 2 / (K : ℝ) ^ j))

/-- The prime-window limit, the two preliminary tails, and C19.2. Fix λ first,
then take Y large. For each fixed positive mass-bound constant c, the errors
tend to zero uniformly over all intervals satisfying the lower bound. -/
def centreCounting : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ L : ℝ, 10 < L ∧ ∀ lam : ℝ, L ≤ lam →
      Tendsto (fun Y => reciprocalSum (primeWindow lam Y)) atTop (𝓝 lam) ∧
      (∀ᶠ Y : ℝ in atTop,
        let P := primeWindow lam Y
        let K := productLength Y
        let b := cutoffCount lam
        ProfiniteInt.haar.real {z | divisibilityCount P z < 4} +
          ProfiniteInt.haar.real {z | b < divisibilityCount P z} < η / 10 ∧
        1 - η ≤ (∫ z, (cutoff P b).toFun z ∂ProfiniteInt.haar) ∧
        ∀ T₀ : ℝ, 0 < reciprocalMass (divisorSet P K T₀) →
          1 - η ≤ ∫ z, centreWeight (divisorSet P K T₀) P b z ∂ProfiniteInt.haar) ∧
      (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
        ∀ T₀ : ℝ, intervalMassBound c lam Y T₀ →
          let P := primeWindow lam Y
          let K := productLength Y
          let b := cutoffCount lam
          let E := divisorSet P K T₀
          let ν := divisibilityCount P
          let N₀ := eligibleCount E P b
          let ρ := centreWeight E P b
          weightCap E K b * countTail P (K + extraCount lam) ∈ Set.Icc 0 ε ∧
          (∫ z in {z | K + 4 ≤ ν z ∧ 0 < N₀ z}, ρ z / (N₀ z : ℝ)
            ∂ProfiniteInt.haar) ∈ Set.Icc 0 ε ∧
          (∫ z in {z | ν z < K + 4}, ρ z ∂ProfiniteInt.haar) ≤ η / 10 + ε ∧
          (∫ z in {z | ν z < K + 4}, ρ z ∂ProfiniteInt.haar) ≤
            ProfiniteInt.haar.real {z | ν z < 4} + (K : ℝ) / Y)

end ComplexShiftLimits.Companion.EligibleCountSpec
