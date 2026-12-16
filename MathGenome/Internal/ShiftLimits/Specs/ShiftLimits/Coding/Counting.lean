import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Coding.CountingSpec

open OrdinaryV89 OrdinaryV89.AffineCentreSpec OrdinaryV89.AffineGatesSpec

/-- The reciprocal division law and the initial weight in Section 26.1. -/
def centreDataStatement : Prop :=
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

/-- The factorial upper tail and the relative estimate used in Lemma 26.2. -/
def tailBoundsStatement : Prop :=
  (∀ (P : Finset Nat.Primes) (n : ℕ),
    countTail P n ≤ reciprocalSum P ^ n / (n.factorial : ℝ)) ∧
  (∀ (lam c : ℝ), 10 < lam → 0 < c → ∀ j : ℕ, 0 < j →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop, ∀ T₀ : ℝ, intervalMassBound c lam Y T₀ →
      let P := primeWindow lam Y
      let K := productLength Y
      countTail P (K + j) / reciprocalMass (divisorSet P K T₀) ≤
        C * ((K : ℝ) ^ 2 / (K : ℝ) ^ j))

/-- The centre interval exists for all sufficiently large real lower endpoints.
The bounds of Lemma 26.2 are uniform over intervals at any fixed positive
mass-bound constant. -/
def centreCountingStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ L : ℝ, 10 < L ∧ ∀ lam : ℝ, L ≤ lam →
      Tendsto (fun Y => reciprocalSum (primeWindow lam Y)) atTop (𝓝 lam) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ Y in atTop,
        let P := primeWindow lam Y
        let K := productLength Y
        let b := cutoffCount lam
        ProfiniteInt.haar.real {z | divisibilityCount P z < 4} +
          ProfiniteInt.haar.real {z | b < divisibilityCount P z} < η / 10 ∧
        1 - η ≤ (∫ z, (cutoff P b).toFun z ∂ProfiniteInt.haar) ∧
        ∃ T₀ : ℝ, intervalMassBound c lam Y T₀ ∧
          1 - η ≤ ∫ z, centreWeight (divisorSet P K T₀) P b z ∂ProfiniteInt.haar) ∧
      (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop,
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

end ShiftLimits.Coding.CountingSpec
