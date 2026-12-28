import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMovePoints

namespace JointTopology.AnnulusDiskMove
open SmoothManifolds ModelData HandleData Set
universe u

def movePairType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [ConnectedSpace X] {k : ModelKind}
    (S : Manifold 2 k X), IsClosedManifold S →
    ∀ (N₀ N₁ : Body.{u} 2), Cap.Disks N₀ 2 → Cap.Disks N₁ 2 →
    ∀ (j₀ : N₀.X → X) (j₁ : N₁.X → X),
      IsSmoothEmbedding N₀.smooth S j₀ → IsSmoothEmbedding N₁.smooth S j₁ →
      ∃ F : X → X, IsDiffeomorphism S S F ∧ F '' range j₀ = range j₁

end JointTopology.AnnulusDiskMove
