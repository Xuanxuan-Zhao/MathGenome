import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReindex
import Mathlib.Topology.Homotopy.Contractible

namespace JointTopology.Bundles.Expected
universe u v w

/-- Equivariance for any family of right translations. Take H a subgroup,
φ the inclusion and A its action, or take H = G and φ the identity. -/
def equivariantJoinHomotopy : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] (H : Type v) (φ : H → G)
    (X : Type w) [TopologicalSpace X] (A : X → H → X) (f g : C(X, EG G)),
    (∀ x h, f (A x h) = (EG.action G).act (f x) (φ h)) →
    (∀ x h, g (A x h) = (EG.action G).act (g x) (φ h)) →
    f.HomotopicWith g (fun k => ∀ x h, k (A x h) = (EG.action G).act (k x) (φ h))

def contractibleJoin : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G], ContractibleSpace (EG G)

end JointTopology.Bundles.Expected
