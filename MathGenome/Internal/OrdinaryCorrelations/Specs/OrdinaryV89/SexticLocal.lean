import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows

namespace OrdinaryV89.SexticLocal.Spec

open LocalUniformity.Eisenstein CompletedSpec SexticRows.Spec

noncomputable section

/-- The scale in (cut-local-est), before the arbitrarily small power loss. -/
def estimateScale (D R : ℝ) : ℝ :=
  sigmaValue D R * D ^ (1 / 6 - 1 / 300 : ℝ)

/-- Proposition B.4 for the truncated pairing at (X=\Sigma/F). -/
def truncatedEstimate : Prop :=
  ∀ {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (I ratios : CompactRatios) (hUpper ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D R F H : ℝ) (f : SquarefreeGoodIdeal S) (V : Test I) (X : PositiveScale)
        (c : rowIndexValue H → ℂ),
        rangeValue ratios hUpper f D R F H → testBoundValue V →
        X.val = xValue D R F → coefficientBoundValue H c →
        ‖rowPairingValue data ξ f.val V X H c‖ ^ 2 ≤ C * D ^ ε * estimateScale D R

/-- The equivalent squared row norm used by duality after Proposition B.4. -/
def dualEstimate : Prop :=
  ∀ {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (I ratios : CompactRatios) (hUpper ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D R F H : ℝ) (f : SquarefreeGoodIdeal S) (V : Test I) (X : PositiveScale),
        rangeValue ratios hUpper f D R F H → testBoundValue V →
        X.val = xValue D R F →
        (∑' k : rowIndexValue H, ‖pValue data ξ k.val f.val V X‖ ^ 2) ≤
          C * D ^ ε * estimateScale D R

end

end OrdinaryV89.SexticLocal.Spec
