import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMass

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffineGatesSpec

open AffineCentreSpec

noncomputable section

def countTail (P : Finset Nat.Primes) (n : ℕ) : ℝ :=
  ProfiniteInt.haar.real {z | n ≤ divisibilityCount P z}

/-- The condition on the chosen interval from the preceding reciprocal-mass estimate. -/
def intervalMassBound (c lam Y T₀ : ℝ) : Prop :=
  let P := primeWindow lam Y
  let K := productLength Y
  let m := reciprocalMass (divisorSet P K T₀)
  1 ≤ T₀ ∧ 0 < m ∧
    c * reciprocalSum P ^ K / ((K.factorial : ℝ) * K * Real.log Y) ≤ m

def upperTailStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (n : ℕ),
    countTail P n ≤ reciprocalSum P ^ n / (n.factorial : ℝ)

/-- The implied constant is independent of the interval satisfying the mass
estimate with the fixed constant c. -/
def relativeTailStatement : Prop :=
  ∀ (lam c : ℝ), 10 < lam → 0 < c → ∀ j : ℕ, 0 < j →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop, ∀ T₀ : ℝ, intervalMassBound c lam Y T₀ →
      let P := primeWindow lam Y
      let K := productLength Y
      countTail P (K + j) / reciprocalMass (divisorSet P K T₀) ≤
        C * ((K : ℝ) ^ 2 / (K : ℝ) ^ j)

/-- The finite bound for the low-count mass, with the cost of common prime factors. -/
def lowCountMassStatement : Prop :=
  ∀ (lam Y T₀ : ℝ), 0 < Y →
    let P := primeWindow lam Y
    let K := productLength Y
    let b := cutoffCount lam
    let E := divisorSet P K T₀
    0 < reciprocalMass E →
    (∫ z in {z | divisibilityCount P z < K + 4}, centreWeight E P b z
        ∂ProfiniteInt.haar) ≤
      ProfiniteInt.haar.real {z | divisibilityCount P z < 4} + (K : ℝ) / Y

/-- Lemma 18.2, with both vanishing terms and the upper bound on the low-count mass.
The eventual estimates hold uniformly over admissible interval choices. -/
def countingEstimatesStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ L : ℝ, 10 < L ∧ ∀ lam : ℝ, L ≤ lam → ∀ c : ℝ, 0 < c →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ T₀ : ℝ, intervalMassBound c lam Y T₀ →
        let P := primeWindow lam Y
        let K := productLength Y
        let b := cutoffCount lam
        let E := divisorSet P K T₀
        weightCap E K b * countTail P (K + extraCount lam) ≤ ε ∧
        (∫ z in {z | K + 4 ≤ divisibilityCount P z ∧ 0 < eligibleCount E P b z},
          centreWeight E P b z / (eligibleCount E P b z : ℝ)
            ∂ProfiniteInt.haar) ≤ ε ∧
        (∫ z in {z | divisibilityCount P z < K + 4}, centreWeight E P b z
            ∂ProfiniteInt.haar) ≤ η / 10 + ε

end

end OrdinaryV89.AffineGatesSpec
