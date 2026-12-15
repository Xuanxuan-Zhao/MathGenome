import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLocal

namespace OrdinaryV89.SexticRestrictedRow.Spec

open LocalUniformity.Eisenstein CompletedSpec SexticRows.Spec

noncomputable section

/-- The squared norm over nonzero lattice rows after imposing `(n,r)=1`
on the squarefree columns in the final transformation of Appendix B. -/
def restrictedEstimate : Prop :=
  ∀ {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (I rBand fBand : CompactRatios) (hUpper ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D R F H : ℝ) (r f : SquarefreeGoodIdeal S) (V : Test I) (X : PositiveScale),
        SexticEnergy.Spec.rangeValue rBand fBand r f D R F →
        0 < hUpper → 1 ≤ H → H ≤ hUpper * (D / R ^ 2) →
        testBoundValue V → X.val = xValue D R F →
        (∑' k : rowIndexValue H,
          ‖SexticEnergy.Spec.restrictedRowValue data ξ k.val r f V X‖ ^ 2) ≤
          C * D ^ ε * SexticLocal.Spec.estimateScale D R

end

end OrdinaryV89.SexticRestrictedRow.Spec
