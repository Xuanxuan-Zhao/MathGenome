import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BRiskData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open Filter MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.B5ThresholdSpecs

universe u

/-- The fixed-threshold estimate in temporary units. The seed and the range
parameters are fixed before taking the height large. The valuation test is
centered under Haar probability, and only the sample and offset are averaged. -/
def singleStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : BPrefixModelSpecs.prefixModelValue Ω}
    {O : BPrefixModelSpecs.observableValue P} {η : ℝ} (seed : BCodingDataSpecs.seedValue O η),
    ∃ (P' : BPrefixModelSpecs.prefixModelValue Ω) (O' : BPrefixModelSpecs.observableValue P'),
      CodingScaleSpec.Rescales P P' seed.T₀.val seed.T₀.property ∧
      P'.M BScoresSpecs.unitCutoffValue = P.M seed.T₀ ∧
      O'.V = O.V ∧ O'.χ = O.χ ∧
      ∀ (C₀ D₀ : ℝ), BScoresSpecs.allowedParametersValue C₀ D₀ →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop,
        ∀ (b d : ℕ+) (w : BScoresSpecs.marksValue H C₀) (s : ℝ)
          (Q : ResidueSpecs.profiniteIntValue → ℝ),
          BScoresSpecs.admissibleMultiplierValue H C₀ b.val →
          d.val ∈ BScoresSpecs.auxiliaryFactorsValue H →
          (∀ z, Q z ∈ Set.Icc (0 : ℝ) 1) →
          (∀ z z', (∀ p ∈ BScoresSpecs.poolValue H C₀,
            ResidueSpecs.extendedValuationValue p z = ResidueSpecs.extendedValuationValue p z') →
            Q z = Q z') →
          |∫ x : Ω × ℝ,
              BCodingDataSpecs.seedWeightValue seed (P'.z x.1) *
                (Q (P'.z x.1) - ∫ z, Q z ∂ResidueSpecs.haarValue) *
                BRiskDataSpecs.riskValue O' H C₀ w (P'.D (b * d) x.1) x.2 s
              ∂((P'.M BScoresSpecs.unitCutoffValue).prod BRiskDataSpecs.offsetLawValue)| ≤
            8 * Real.sqrt η + ε

end ArithmeticShiftLaws.B5ThresholdSpecs
