import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.PrimalWeakMetrizable
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeparableWeakCompact

namespace JointAnalysis.AN08.C01_05

open ExpandedFA.P1
universe u v

theorem ball : Spec.ball.{u,v} :=
  PrimalWeakMetrizable.primal_ball_weak_metrizable_iff_separable_dual

theorem compact : Spec.compact.{u,v} := by
  intro 𝕜 X _ _ _ _ K
  exact SeparableWeakCompact.weak_compact_metrizable 𝕜 X (⊤ : Submodule 𝕜 X) K
    (fun _ _ => Submodule.mem_top)

end JointAnalysis.AN08.C01_05
