import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C15CompactApproximation

open ExpandedFA.P1
namespace JointAnalysis.AN08.Bases.Spec
universe u v

def uniformCompactType : Prop :=
  C15CompactApproximation.Spec.RawUniformCompactConvergence.{u,v}

/-- The same sequence of initial projections works on every compact set. -/
def compactApproximantsType : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {e : ℕ → E}
    (h : C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e),
    ∃ P : ℕ → E →L[𝕜] E,
      (∀ N x, P N x = initialSumValue h N x) ∧
      (∀ N, ‖P N‖ ≤ C15PartialSums.Spec.basisConstant P) ∧
      (∀ N, (P N).toLinearMap.range = Submodule.span 𝕜 (e '' ↑(Finset.range N))) ∧
      (∀ N, FiniteDimensional 𝕜 (P N).toLinearMap.range) ∧
      (∀ N, Module.finrank 𝕜 (P N).toLinearMap.range = N) ∧
      ∀ A : Set E, IsCompact A → ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ A, ‖P N x - x‖ < ε

end JointAnalysis.AN08.Bases.Spec
