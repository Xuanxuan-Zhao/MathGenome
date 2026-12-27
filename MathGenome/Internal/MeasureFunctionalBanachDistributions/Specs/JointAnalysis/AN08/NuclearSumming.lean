import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05

namespace JointAnalysis.AN08.Summing.Spec
open Specs.JointAnalysis.AN07 Specs.JointAnalysis.AN08
universe u v

def nuclearCost_mem_constantsType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y),
    IsNuclearRepresentation T φ y → nuclearCost φ y ∈ constants 1 T

def nuclear_summingType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (h : IsNuclearMap T),
    AbsolutelySumming 1 T ∧ piNorm 1 T ≤ nuclearNorm ⟨T, h⟩

end JointAnalysis.AN08.Summing.Spec
