import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearMap
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

namespace Specs.JointAnalysis.AN07
universe u v w

def nuclearSeries : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} {φ : ℕ → X →L[𝕜] 𝕜} {y : ℕ → Y},
    IsNuclearRepresentation T φ y →
    HasSum (fun j => (φ j).smulRight (y j)) T ∧
    ∀ s : Finset ℕ, FiniteDimensional 𝕜
      (LinearMap.range (∑ j ∈ s, (φ j).smulRight (y j)).toLinearMap)

def nuclearCompact : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y}, IsNuclearMap T →
    ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (T '' s))

def finiteRankNuclear : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y}, FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) →
    IsNuclearMap T

end Specs.JointAnalysis.AN07
