import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace JointAnalysis.AN07.D01_14.Spec

/-- Nuclearity for the norm topology on a real or complex Banach space. -/
def NuclearBanach : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    letI := NormedSpace.restrictScalars ℝ 𝕜 E
    letI := IsScalarTower.restrictScalars ℝ 𝕜 E
    D01_10.Spec.NuclearSpaceValue 𝕜 E ↔ FiniteDimensional 𝕜 E

end JointAnalysis.AN07.D01_14.Spec
