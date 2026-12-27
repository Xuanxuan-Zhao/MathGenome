import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open ExpandedFA.P1

namespace JointAnalysis.AN07.D01_04Spec

def ProductExample : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜],
    FrechetSpace 𝕜 (ℕ → 𝕜) ∧ IsMontel 𝕜 (ℕ → 𝕜) ∧
      ¬ ∃ p : Seminorm 𝕜 (ℕ → 𝕜), (∀ x, p x = 0 ↔ x = 0) ∧
        WithSeminorms (fun _ : Unit => p)

def BanachFailure : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E], ¬ FiniteDimensional 𝕜 E →
      letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
      ¬ IsSemiMontel E

end JointAnalysis.AN07.D01_04Spec
