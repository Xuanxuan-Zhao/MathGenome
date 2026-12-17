import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BRiskData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators

namespace ArithmeticShiftLaws.B4EnergySpecs

noncomputable section

universe u

abbrev meanMarkCostType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {Q : BPrefixModelSpecs.prefixModelValue Ω},
    BPrefixModelSpecs.observableValue Q → (ResidueSpecs.profiniteIntValue → ℝ) →
      ℕ → ℝ → ℝ → ℕ+ → ℝ

/-- The normalized cost at the origin in (key), with the sample drawn in the
seed's rescaled units. The sum uses pool primes dividing the lower residue
and excludes the prime factors of the fixed multiplier. -/
def meanMarkCostValue : meanMarkCostType.{u} :=
  fun {_} _ {Q} O ρ H C₀ D₀ b =>
    ∫ draw,
      let x := draw.1.1
      let d := BScoresSpecs.positiveScaleValue draw.1.2
      let w := draw.2.1
      let ξ := draw.2.2
      let z := Q.z x
      let y := Q.D (b * d) x
      ρ z / (BScoresSpecs.totalValuationAtLeastOneValue H C₀ z : ℝ) *
        ∑ p ∈ BScoresSpecs.originPrimesValue H C₀ b.val z,
          BRiskDataSpecs.markCostValue O H C₀ w p y ξ / BScoresSpecs.markProbabilityValue H D₀
    ∂BScoresSpecs.drawLawValue Q.toPrefixData H C₀ D₀

/-- MB.4. Fix the seed at accuracy `η` and change units by its cutoff.
For each fixed allowed pair of parameters the upper error above `6 * η`
vanishes uniformly over admissible multipliers. -/
def markEnergyStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : BPrefixModelSpecs.prefixModelValue Ω}
    (O : BPrefixModelSpecs.observableValue P) {η : ℝ} (s : BCodingDataSpecs.seedValue O η),
    ∃ Q : BPrefixModelSpecs.prefixModelValue Ω,
      CodingScaleSpec.Rescales P Q s.T₀.val s.T₀.property ∧
      ∃ O' : BPrefixModelSpecs.observableValue Q, O'.V = O.V ∧ O'.χ = O.χ ∧
        (∀ i, BPrefixModelSpecs.letterValue O' i = BPrefixModelSpecs.letterValue O i) ∧
        ∀ C₀ D₀ : ℝ, BScoresSpecs.allowedParametersValue C₀ D₀ →
          ∀ ε > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+,
            BScoresSpecs.admissibleMultiplierValue H C₀ b.val →
              meanMarkCostValue O' (BCodingDataSpecs.seedWeightValue s) H C₀ D₀ b ≤ 6 * η + ε

end

end ArithmeticShiftLaws.B4EnergySpecs
