import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_01

namespace JointAnalysis.AN08.Moduli.Spec
open ExpandedFA.P1
universe u v

def dualFormula : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (t : ℝ), 0 ≤ t →
    SmoothnessDefinitions.Spec.ModulusValue 𝕜 (E →L[𝕜] 𝕜) t =
      sSup {r : ℝ | ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 2 ∧
        r = t * ε / 2 - RotundDefinitions.Spec.ModulusValue 𝕜 E ε}

end JointAnalysis.AN08.Moduli.Spec
