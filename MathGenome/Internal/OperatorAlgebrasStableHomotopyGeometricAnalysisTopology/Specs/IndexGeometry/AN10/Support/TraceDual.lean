import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies

noncomputable section
namespace IndexGeometry.AN10.TraceDual.Spec
open TraceClass ExpandedFA.TraceIdeals.TraceClassDefinitions
universe u

def duality : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ∃ e : (H →L[ℂ] H) ≃ₗᵢ[ℂ] (S₁ H →L[ℂ] ℂ),
      ∀ T s, e T s = trace (T * op s)

/-- Weak-star topology pulled back by the trace pairing, i.e. pointwise on S₁. -/
def weakStar : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    C05.Spec.ultraweak H = TopologicalSpace.induced
      (fun (T : H →L[ℂ] H) (s : S₁ H) => trace (T * op s)) Pi.topologicalSpace

def functionals : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
    @Continuous _ _ (C05.Spec.ultraweak H) inferInstance f ↔
      ∃ s : S₁ H, ∀ T, f T = trace (T * op s)
end IndexGeometry.AN10.TraceDual.Spec
