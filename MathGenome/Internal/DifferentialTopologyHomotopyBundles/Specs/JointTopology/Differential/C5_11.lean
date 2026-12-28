import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOpenImmerse
import Mathlib.Analysis.Complex.Circle

namespace JointTopology.Contracts
open SmoothManifolds ModelData BoundaryInverseData
universe u

def strongWhitneyImmersionType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m →
    ∃ T : Manifold (2*m-1) .euclidean (Euclidean (2*m-1)),
      euclideanChart _ ∈ T.smoothStructure.val ∧
      ∃ f : M → Euclidean (2*m-1), IsSmoothImmersion S T f

/-- The line is represented by its single real coordinate. -/
def circleNoImmersionType : Prop :=
  ∀ {a : ModelKind} (S : Manifold 1 a Circle), IsBoundaryless S →
    ∀ T : Manifold 1 .euclidean (Euclidean 1), euclideanChart 1 ∈ T.smoothStructure.val →
      ∀ f : Circle → Euclidean 1, ¬ IsSmoothImmersion S T f

end JointTopology.Contracts
