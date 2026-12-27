import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TensorFunctors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PiLinearize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.EpsRealization
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PiQuotient

namespace JointAnalysis.AN08.C06_02
open AN07

theorem estimates : C06_02Spec.estimates := by
  intro 𝕜 X Y _ _ _ _ _
  exact ⟨TensorEstimates.injective_le_projective (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y),
    TensorEstimates.cross (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)
      continuous_norm continuous_norm⟩

theorem projectiveDual : C06_02Spec.projectiveDual := by
  intro 𝕜 X Y _ _ _ _ _
  obtain ⟨c, h, e, he⟩ := PiLinearize.linearization 𝕜 X Y 𝕜
  refine ⟨c, h, e.symm, ?_⟩
  intro f x y
  exact (he (e.symm f) x y).symm.trans (DFunLike.congr_fun (e.apply_symm_apply f) _)

theorem continuous_maps_subspaces_quotients : C06_02Spec.statement :=
  ⟨D03_02.norms, estimates, TensorFunctors.extensions, PiLinearize.linearization,
    projectiveDual, EpsRealization.inclusions, EpsRealization.realization,
    PiQuotient.isometricQuotient⟩

end JointAnalysis.AN08.C06_02
