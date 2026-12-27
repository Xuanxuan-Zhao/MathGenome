import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C02QuotientMap

namespace JointAnalysis.AN07.C01_03

theorem quotient_norm : Spec.QuotientNorm := by
  intro 𝕜 E _ _ _ M hM
  exact ⟨fun x => (ExpandedFA.P1.C02QuotientNorm.distanceSeminorm_mk 𝕜 E M x).1,
    fun _ => norm_eq_zero, M.isOpenQuotientMap_mkQL, Submodule.Quotient.norm_mk_le M⟩

theorem factorization : Spec.Factorization := by
  intro 𝕜 E F _ _ _ _ _ M hM T hT
  exact ExpandedFA.P1.C02QuotientMap.quotient_bounded_factorization 𝕜 E F M hM T hT

theorem quotient_complete : Spec.QuotientComplete := by
  intro 𝕜 E _ _ _ M _ _
  exact Submodule.Quotient.completeSpace M

end JointAnalysis.AN07.C01_03
