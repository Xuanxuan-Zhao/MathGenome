import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows

namespace OrdinaryV89.SexticSmallCompleted.Spec

open LocalUniformity.Eisenstein CompletedSpec

/-- The completed row pairing at the small cube-factor scales of (cut-bilin). -/
def completedEstimate : Prop :=
  ∀ {moduli S} (D₀ : ResidueData moduli S) (ξ : ResidueCharacter D₀)
    (ratios I : CompactRatios) (hUpper ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
    ∀ (f : SquarefreeGoodIdeal S) (D R F H : ℝ),
      SexticRows.Spec.rangeValue ratios hUpper f D R F H →
      R < D ^ (1 / 100 : ℝ) → F < D ^ (1 / 100 : ℝ) →
      ∀ (b : NonzeroIdeal), (idealNorm b : ℝ) ≤ D ^ (1 / 50 : ℝ) →
      ∀ (V : Test I), SexticRows.Spec.testBoundValue V →
      ∀ (Y : PositiveScale),
        Y.val = SexticRows.Spec.xValue D R F / (idealNorm b : ℝ) ^ 3 →
      ∀ (c : SexticRows.Spec.rowIndexValue H → ℂ),
        SexticRows.Spec.coefficientBoundValue H c →
        ‖∑' k, c k * SexticRows.Spec.tValue D₀ ξ k.val f.val V Y‖ ^ 2 ≤
          C * D ^ ε * (F * H + F ^ 3 * H ^ 2 / Y.val)

end OrdinaryV89.SexticSmallCompleted.Spec
