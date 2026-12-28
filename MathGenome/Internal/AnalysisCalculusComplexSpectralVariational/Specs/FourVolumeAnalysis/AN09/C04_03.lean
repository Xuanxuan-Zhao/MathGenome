import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DualGraph
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

open ExpandedFA.Unbounded BanachAdjointSpec
namespace FourVolumeAnalysis.AN09.BanachSpec

def vertical : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    ∀ y : Y, (0, y) ∈ closure (A.graph : Set (X × Y)) ↔
      ∀ g ∈ (adjointValue A).domain, g y = 0

def weakStarCriterion : Prop :=
  ∀ {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (D : Submodule 𝕜 (Y →L[𝕜] 𝕜)),
    (∀ y : Y, (∀ g ∈ D, g y = 0) → y = 0) ↔
      Dense (StrongDual.toWeakDual '' (D : Set (Y →L[𝕜] 𝕜)))

def closability : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : Operator 𝕜 X Y), Dense (A.domain : Set X) →
    (A.IsClosable ↔ ∀ y : Y, (∀ g ∈ (adjointValue A).domain, g y = 0) → y = 0) ∧
    (A.IsClosable ↔ Dense (StrongDual.toWeakDual ''
      ((adjointValue A).domain : Set (Y →L[𝕜] 𝕜))))

end FourVolumeAnalysis.AN09.BanachSpec
