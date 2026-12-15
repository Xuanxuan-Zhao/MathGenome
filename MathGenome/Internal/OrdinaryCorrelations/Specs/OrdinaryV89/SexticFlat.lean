import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows

namespace OrdinaryV89.SexticFlat.Spec

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.CompletedSpec
open SexticRows.Spec

noncomputable section

def flatTerms (H Y : ℝ) : ℝ :=
  H + Y * H ^ (1 / 6 : ℝ) + H ^ (5 / 6 : ℝ) * Y ^ (1 / 3 : ℝ) +
    H ^ (1 / 3 : ℝ) * Y ^ (5 / 6 : ℝ)

/-- The large-sieve estimate for the truncated pairing at every positive scale (Y le X). -/
def flatStatement : Prop :=
  ∀ {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (I ratios : CompactRatios) (hUpper : ℝ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D R F H : ℝ) (f : SquarefreeGoodIdeal S) (V : Test I) (Y : PositiveScale)
        (c : rowIndexValue H → ℂ),
        rangeValue ratios hUpper f D R F H → testBoundValue V →
        Y.val ≤ xValue D R F → coefficientBoundValue H c →
        ‖rowPairingValue data ξ f.val V Y H c‖ ^ 2 ≤ C * D ^ ε * flatTerms H Y.val

/-- The application to a shortened column scale or a large row divisor. -/
def largeFactorStatement : Prop :=
  ∀ {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (I ratios : CompactRatios) (hUpper : ℝ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D R F H : ℝ) (f : SquarefreeGoodIdeal S) (V : Test I) (Y : PositiveScale)
        (c : rowIndexValue H → ℂ) (F₁ : ℝ),
        rangeValue ratios hUpper f D R F H → testBoundValue V →
        Y.val ≤ xValue D R F → coefficientBoundValue H c →
        Y.val = sigmaValue D R / F₁ → D ^ (1 / 100 : ℝ) ≤ max R F₁ →
        ‖rowPairingValue data ξ f.val V Y H c‖ ^ 2 ≤
          C * D ^ ε * (sigmaValue D R * D ^ (1 / 6 - 1 / 300 : ℝ))

end

end OrdinaryV89.SexticFlat.Spec
