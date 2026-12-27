import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C04DualComplete
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C04DualMaps

namespace JointAnalysis.AN07.C01_05

open ExpandedFA.P1

theorem dual_complete : Spec.DualComplete :=
  C04DualComplete.dual_completeSpace

theorem evaluation : Spec.Evaluation := by
  intro 𝕜 E _ _ _ x
  exact ⟨fun _ => rfl, C04EvaluationContractive.canonicalEvaluation_norm_le 𝕜 E x⟩

theorem transpose : Spec.Transpose := by
  intro 𝕜 E F _ _ _ _ _ T
  exact ⟨fun _ => rfl, C04DualMaps.banachTranspose_norm_le 𝕜 E F T⟩

theorem transpose_comp : Spec.TransposeComp := by
  intro 𝕜 E F G _ _ _ _ _ _ _ S T
  exact C04DualMaps.banachTranspose_comp 𝕜 E F G S T

end JointAnalysis.AN07.C01_05
