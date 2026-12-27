import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_01
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

namespace JointAnalysis.AN07.C01_03.Spec

universe u v w

def QuotientNorm : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) [IsClosed (M : Set E)],
    (∀ x : E, ‖M.mkQ x‖ = sInf ((fun m : E => ‖x - m‖) '' (M : Set E))) ∧
    (∀ z : E ⧸ M, ‖z‖ = 0 ↔ z = 0) ∧
    IsOpenQuotientMap M.mkQL ∧
    (∀ x : E, ‖M.mkQ x‖ ≤ ‖x‖)

def Factorization : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (M : Submodule 𝕜 E) [IsClosed (M : Set E)] (T : E →L[𝕜] F),
    (∀ m ∈ M, T m = 0) →
    ∃ U : (E ⧸ M) →L[𝕜] F, (∀ x, U (M.mkQ x) = T x) ∧ ‖U‖ = ‖T‖ ∧
      ∀ V : (E ⧸ M) →L[𝕜] F, (∀ x, V (M.mkQ x) = T x) → V = U

def QuotientComplete : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) [IsClosed (M : Set E)] [CompleteSpace E], CompleteSpace (E ⧸ M)

end JointAnalysis.AN07.C01_03.Spec
