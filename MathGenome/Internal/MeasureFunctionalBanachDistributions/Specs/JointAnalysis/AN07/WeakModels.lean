import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12WeakStar
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C04CanonicalMap
import Mathlib.Analysis.Normed.Module.DoubleDual

namespace JointAnalysis.AN07.WeakModels.Spec

open ExpandedFA.P1 C12DualPairSpec C04CanonicalMap.Spec C12WeakStar.Spec
universe u v w

def initial : Prop := C12DualPairSpec.Initial.{u,v,w}
def finiteBasis : Prop := C12DualPairSpec.NeighborhoodBasis.{u,v,w}

/-- The tests are the continuous dual for the given topology on E. -/
def weak : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E],
    DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E) =
      TopologicalSpace.induced (toWeakSpace 𝕜 E) (instTopologicalSpaceWeakSpace 𝕜 E)

def weakStar : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E],
    DualPairTopologyValue 𝕜 (E →L[𝕜] 𝕜) E (topDualPairing 𝕜 E).flip =
      TopologicalSpace.induced
        (StrongDual.toWeakDual : (E →L[𝕜] 𝕜) ≃ₗ[𝕜] WeakDual 𝕜 E)
        (instTopologicalSpaceWeakDual 𝕜 E)

def evaluation : Prop := EvaluationFormula.{u,v}

def canonical : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    CanonicalEvaluationValue 𝕜 E = NormedSpace.inclusionInDoubleDual 𝕜 E

def reflexive : Prop := ReflexivityCharacterization.{u,v}

/-- Apply also with E replaced by its norm dual to obtain the bidual topologies. -/
def dualModels : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    DualWeakTopologyValue 𝕜 E =
      TopologicalSpace.induced (toWeakSpace 𝕜 (E →L[𝕜] 𝕜))
        (instTopologicalSpaceWeakSpace 𝕜 (E →L[𝕜] 𝕜)) ∧
    WeakStarTopologyValue 𝕜 E =
      TopologicalSpace.induced
        (StrongDual.toWeakDual : (E →L[𝕜] 𝕜) ≃ₗ[𝕜] WeakDual 𝕜 E)
        (instTopologicalSpaceWeakDual 𝕜 E)

end JointAnalysis.AN07.WeakModels.Spec
