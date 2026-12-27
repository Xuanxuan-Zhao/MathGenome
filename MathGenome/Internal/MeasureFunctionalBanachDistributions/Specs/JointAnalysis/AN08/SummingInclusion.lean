import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05

universe u v
namespace JointAnalysis.AN08.Summing.Spec

def constants_monoType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {p q : ℝ} (_hp : 1 ≤ p) (_hpq : p ≤ q) (T : X →L[𝕜] Y),
    constants p T ⊆ constants q T

end JointAnalysis.AN08.Summing.Spec
