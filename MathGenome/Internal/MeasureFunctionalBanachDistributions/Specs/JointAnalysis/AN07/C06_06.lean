import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C24Faces

namespace JointAnalysis.AN07.C06_06.Spec

universe u v

/-- Intersection of all absolutely convex supersets containing zero. -/
def absoluteHull (𝕜 : Type u) {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : Set E) : Set E :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  {x | ∀ A : Set E, 0 ∈ A → K ⊆ A → AbsolutelyConvex 𝕜 A → x ∈ A}

def krein : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (K : Set E),
    IsCompact (toWeakSpace 𝕜 E '' K) →
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    IsCompact (toWeakSpace 𝕜 E '' closure (convexHull ℝ K)) ∧
    IsCompact (toWeakSpace 𝕜 E '' closure (absoluteHull 𝕜 K))

def kreinMilman : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [T2Space E], ExpandedFA.P1.LCS 𝕜 E →
    ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
      K = closure (convexHull ℝ (ExpandedFA.P1.C24FacesSpec.extremePoints K))

end JointAnalysis.AN07.C06_06.Spec
