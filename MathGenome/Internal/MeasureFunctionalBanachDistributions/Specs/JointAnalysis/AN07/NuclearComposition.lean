import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearMap

namespace Specs.JointAnalysis.AN07

universe u v w a b

def nuclearComposition : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {U : Type a} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    {V : Type b} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {T : X →L[𝕜] Y} {φ : ℕ → X →L[𝕜] 𝕜} {y : ℕ → Y},
    IsNuclearRepresentation T φ y → ∀ (A : U →L[𝕜] X) (B : Y →L[𝕜] V),
      IsNuclearRepresentation (B.comp (T.comp A)) (fun j => (φ j).comp A) (fun j => B (y j)) ∧
      nuclearCost (fun j => (φ j).comp A) (fun j => B (y j)) ≤ ‖B‖ * nuclearCost φ y * ‖A‖

def nuclearMapComposition : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {U : Type a} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    {V : Type b} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {T : X →L[𝕜] Y}, IsNuclearMap T → ∀ (A : U →L[𝕜] X) (B : Y →L[𝕜] V),
      IsNuclearMap (B.comp (T.comp A))

end Specs.JointAnalysis.AN07
