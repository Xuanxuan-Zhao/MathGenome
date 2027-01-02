import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceDual
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section
namespace IndexGeometry.AN10.C05.Spec
open TraceClass Star.Spec ExpandedFA.TraceIdeals.TraceClassDefinitions
universe u

def concretePredual : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
  ∃ N : Submodule ℂ (S₁ H),
    (∀ s, s ∈ N ↔ ∀ x : M, trace (x.val * op s) = 0) ∧
    IsClosed (N : Set (S₁ H)) ∧ CompleteSpace (S₁ H ⧸ N) ∧
    (∀ T : Operator H, (∀ s ∈ N, trace (T * op s) = 0) ↔ T ∈ M) ∧
    (∃ D : M ≃ₗᵢ[ℂ] ((S₁ H ⧸ N) →L[ℂ] ℂ),
      ∃ J : (S₁ H ⧸ N) →ₗᵢ[ℂ] (M →L[ℂ] ℂ),
      (∀ x s, D x (N.mkQ s) = trace (x.val * op s)) ∧
      (∀ q x, J q x = D x q) ∧
      IsClosed (Set.range J) ∧
      TopologicalSpace.induced (Subtype.val : M → Operator H) (ultraweak H) =
        TopologicalSpace.induced (fun x q => D x q) Pi.topologicalSpace) ∧
    (∀ f : M →ₗ[ℂ] ℂ, isNormalFunctional H M f ↔
      ∃ s : S₁ H, ∀ x : M, f x = trace (x.val * op s))

end IndexGeometry.AN10.C05.Spec
