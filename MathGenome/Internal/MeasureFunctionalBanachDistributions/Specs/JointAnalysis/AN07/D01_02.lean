import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BaireBarrels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BarrelUB

open ExpandedFA.P1
open scoped Topology

namespace JointAnalysis.AN07.D01_02Spec
universe u v w z

def baire : Prop := BaireBarrelsSpec.baireBarrelled.{u,v}

def uniformBoundedness : Prop := BarrelUBSpec.UniformBoundedness.{u,v,w,z}

/-- AN07-D01-02. Pointwise boundedness tests each evaluation image.
Equicontinuity at zero uses the common neighborhoods of AN07-C05-02. -/
def scalarConverse : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E →
    (∀ S : Set (E →L[𝕜] 𝕜), (∀ x : E, Bounded ((fun f : E →L[𝕜] 𝕜 => f x) '' S)) →
      ∀ V ∈ 𝓝 (0 : 𝕜), ∃ U ∈ 𝓝 (0 : E), ∀ f ∈ S, f '' U ⊆ V) →
    IsBarrelled 𝕜 E

end JointAnalysis.AN07.D01_02Spec
