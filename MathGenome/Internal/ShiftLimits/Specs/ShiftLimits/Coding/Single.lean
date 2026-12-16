import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRecenter

open Filter MeasureTheory

namespace ShiftLimits.Coding.SingleSpec

open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingRiskSpec CodingRecenterSpec CodingDrawsSpec

universe v

/-- Lemma 15.1 in the temporarily rescaled model. The seed and the range
parameters are fixed before the height tends to infinity. The uniform estimate
uses the original seed prefix law and the risk in the temporary units. -/
def SingleStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (seed : Seed O η),
    ∃ (P' : PrefixModel Ω) (O' : Observable P'),
      Rescales P P' seed.T₀.val seed.T₀.property ∧
      P'.M unitCutoff = P.M seed.T₀ ∧ O'.V = O.V ∧ O'.χ = O.χ ∧
      ∀ (C D : ℝ), 1 < D → D + 20 < C →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop,
        ∀ (b d : ℕ+) (w : Marks H C) (s : ℝ) (Q : ProfiniteInt → ℝ),
          AdmissibleMultiplier H C b.val → d.val ∈ auxiliaryFactors H →
          (∀ z, Q z ∈ Set.Icc (0 : ℝ) 1) →
          (∀ z z', (∀ p ∈ pool H C, CodingWeightSpec.valuation p z =
              CodingWeightSpec.valuation p z') → Q z = Q z') →
          |∫ x : Ω × ℝ,
              seed.rho (P.z x.1) * (Q (P.z x.1) - ∫ z, Q z ∂ProfiniteInt.haar) *
                risk O' H C w (P.D (b * d) x.1) x.2 s
              ∂((P.M seed.T₀).prod offsetLaw)| ≤ 8 * Real.sqrt η + ε

end ShiftLimits.Coding.SingleSpec
