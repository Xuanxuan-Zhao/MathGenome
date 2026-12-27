import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.LpModuli
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C04CanonicalMap
import Mathlib.Analysis.InnerProductSpace.Basic

namespace JointAnalysis.AN08.Moduli.Spec
universe u v

def banach_reflexive : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E],
    UniformlyConvexValue 𝕜 E ∨ UniformlySmoothValue 𝕜 E →
      ExpandedFA.P1.C04CanonicalMap.Spec.IsReflexiveValue 𝕜 E

def hilbert_moduli : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Nontrivial E],
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 →
      1 - Real.sqrt (1 - ε ^ 2 / 4) ≤ deltaValue 𝕜 E ε) ∧
    (∀ t : ℝ, 0 ≤ t → rhoValue 𝕜 E t ≤ Real.sqrt (1 + t ^ 2) - 1)

def classical_lp : Prop := lp_moduli.{u}

end JointAnalysis.AN08.Moduli.Spec
