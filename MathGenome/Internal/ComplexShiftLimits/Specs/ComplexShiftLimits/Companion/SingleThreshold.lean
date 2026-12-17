import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreData

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.SingleThresholdSpec

open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable)
open CodingSeedSpec (Seed)
open CodingScaleSpec (Rescales)
open ScoreDataSpec (AllowedParameters Marks AdmissibleMultiplier auxiliaryFactors pool)

universe u

/-- Companion Lemma C8.1. Once the seed and the range parameters are fixed,
the additive error can be made arbitrarily small by taking the height large,
uniformly in the multiplier, marks, threshold and valuation test. -/
def singleStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (seed : Seed O η),
    ∃ (P' : PrefixModel Ω) (O' : Observable P'),
      Rescales P P' seed.T₀.val seed.T₀.property ∧
      P'.M (CodingRawSpec.integerCutoff 0) = P.M seed.T₀ ∧
      O'.V = O.V ∧ O'.χ = O.χ ∧
      ∀ (C₀ D₀ : ℝ), AllowedParameters C₀ D₀ →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop,
        ∀ (b d : ℕ+) (w : Marks H C₀) (s : ℝ) (Q : ProfiniteInt → ℝ),
          AdmissibleMultiplier H C₀ b.val → d.val ∈ auxiliaryFactors H →
          (∀ z, Q z ∈ Set.Icc (0 : ℝ) 1) →
          (∀ z z', (∀ p ∈ pool H C₀, CodingWeightSpec.valuation p z =
              CodingWeightSpec.valuation p z') → Q z = Q z') →
          |∫ x : Ω × ℝ,
              seed.rho (P'.z x.1) * (Q (P'.z x.1) - ∫ z, Q z ∂ProfiniteInt.haar) *
                RiskDataSpec.riskValue O' H C₀ w (P'.D (b * d) x.1) x.2 s
              ∂((P'.M (CodingRawSpec.integerCutoff 0)).prod RiskDataSpec.offsetLawValue)| ≤
            8 * Real.sqrt η + ε

end ComplexShiftLimits.Companion.SingleThresholdSpec
