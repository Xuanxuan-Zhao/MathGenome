import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DGateData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.EligibleCount

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.D5CountingSpecs

open ComplexShiftLimits.Companion
open DGateDataSpecs

/-- Haar mean and variance of the number of distinct dividing primes. -/
def countMomentsStatement : Prop := EligibleCountSpec.countMoments

/-- Existence of an interval `[T₀, 5 * T₀ / 4]` with reciprocal mass at least
`c * σ^K / (K! * K * log Y)`, with `c > 0` fixed before `Y`. -/
def intervalMassStatement : Prop := EligibleCountSpec.intervalMass

/-- Normalization of the reciprocal law, eligibility by extended valuations,
the weight integral identity, and the pointwise count and weight bounds. -/
def centreDataStatement : Prop := EligibleCountSpec.centreData

/-- The factorial Haar tail bound and its bound relative to the interval mass. -/
def tailBoundsStatement : Prop := EligibleCountSpec.tailBounds

/-- The preliminary Haar bounds and the three estimates of Lemma `lem:gates`.
For each fixed mass-bound constant, the errors are uniform over admissible intervals. -/
def centreCountingStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ L : ℝ, 10 < L ∧ ∀ lam : ℝ, L ≤ lam →
      Tendsto (fun Y => reciprocalSumValue (primeWindowValue lam Y)) atTop (𝓝 lam) ∧
      (∀ᶠ Y : ℝ in atTop,
        let P := primeWindowValue lam Y
        let K := productLengthValue Y
        let b := cutoffCountValue lam
        let μ := ResidueSpecs.haarValue
        μ.real {z | divisibilityCountValue P z < 4} +
          μ.real {z | b < divisibilityCountValue P z} < η / 10 ∧
        1 - η ≤ (∫ z, (cutoffValue P b).toFun z ∂μ) ∧
        ∀ T₀ : ℝ, 0 < reciprocalMassValue (divisorSetValue P K T₀) →
          1 - η ≤ ∫ z, centreWeightValue (divisorSetValue P K T₀) P b z ∂μ) ∧
      (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
        ∀ T₀ : ℝ, DivisorGatesSpec.intervalMassBoundValue c lam Y T₀ →
          let P := primeWindowValue lam Y
          let K := productLengthValue Y
          let b := cutoffCountValue lam
          let E := divisorSetValue P K T₀
          let ν := divisibilityCountValue P
          let N₀ := eligibleCountValue E P b
          let ρ := centreWeightValue E P b
          let μ := ResidueSpecs.haarValue
          weightCapValue E K b * μ.real {z | K + extraCountValue lam ≤ ν z} ∈
            Set.Icc 0 ε ∧
          (∫ z in {z | K + 4 ≤ ν z ∧ 0 < N₀ z}, ρ z / (N₀ z : ℝ) ∂μ) ∈
            Set.Icc 0 ε ∧
          (∫ z in {z | ν z < K + 4}, ρ z ∂μ) ≤ η / 10 + ε ∧
          (∫ z in {z | ν z < K + 4}, ρ z ∂μ) ≤ μ.real {z | ν z < 4} + (K : ℝ) / Y)

end ArithmeticShiftLaws.D5CountingSpecs
