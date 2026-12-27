import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL
open Function

open scoped ENNReal
open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.SequenceProjection.Spec

/-- Synthesis on unit vectors, with a contractive left inverse and the
resulting contractive projection onto the closed span. -/
def Conclusion (𝕜 E : Type u) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (e v : ℕ → E) : Prop :=
  ∃ (S : E →ₗᵢ[𝕜] E) (A : E →L[𝕜] E),
    (∀ j, S (e j) = v j) ∧ ‖A‖ ≤ 1 ∧ (∀ x, A (S x) = x) ∧
    LinearMap.range S.toLinearMap = (Submodule.span 𝕜 (Set.range v)).topologicalClosure ∧
    ∃ Q : E →L[𝕜] E, Q = S.toContinuousLinearMap.comp A ∧ ‖Q‖ ≤ 1 ∧
      (∀ x, Q (Q x) = Q x) ∧ LinearMap.range Q.toLinearMap = LinearMap.range S.toLinearMap

def lpBlocks : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (v : ℕ → SequenceLp 𝕜 p) (I : ℕ → Set ℕ), Pairwise (Disjoint on I) →
      (∀ j, ‖v j‖ = 1) → (∀ j n, n ∉ I j → v j n = 0) →
      Conclusion 𝕜 _ (fun j => lp.single p j 1) v

def c0Blocks : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (v : ℕ → SequenceC0 𝕜) (I : ℕ → Set ℕ),
    Pairwise (Disjoint on I) → (∀ j, ‖v j‖ = 1) →
      (∀ j n, n ∉ I j → (v j).val n = 0) →
      Conclusion 𝕜 _ (C15Canonical.Spec.c0Unit 𝕜) v

end JointAnalysis.AN08.SequenceProjection.Spec
