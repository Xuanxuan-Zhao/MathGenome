import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C14IsomorphismInvariance
import Mathlib.Analysis.Normed.Group.Quotient

namespace JointAnalysis.AN08.C01_04.Spec

open ExpandedFA.P1 C04CanonicalMap.Spec Filter Topology
universe u v w

def isomorphism : Prop := C14IsomorphismInvariance.Spec.IsomorphismInvariance.{u,v,w}

def subspaceAndQuotient : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E → ∀ (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E)),
    letI : IsClosed (M : Set E) := hM
    IsReflexiveValue 𝕜 M ∧ IsReflexiveValue 𝕜 (E ⧸ M)

def dual : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E ↔ IsReflexiveValue 𝕜 (E →L[𝕜] 𝕜)

def weakSubsequence : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    IsReflexiveValue 𝕜 E → ∀ a : ℕ → E, Bornology.IsBounded (Set.range a) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ x : E,
        Tendsto (toWeakSpace 𝕜 E ∘ (a ∘ k)) atTop (𝓝 (toWeakSpace 𝕜 E x))

end JointAnalysis.AN08.C01_04.Spec
