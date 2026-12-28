import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoinChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDisjoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLie

namespace JointTopology.Bundles.Expected
open Specs.Geo0702.Core.Principal
universe u v

/-- TOP06-1.7. The action on X is written out to allow X and G
to belong to independent universes. -/
def milnor : Prop :=
  ∀ {n : ℕ} (G : Type u) [Group G] [TopologicalSpace G]
    (S : JointTopology.Manifold n .euclidean G), LieStructure S →
    T2Space (EG G) ∧ T2Space (BG G) ∧
    (∃ B : PrincipalBundle G (BG G) (EG G),
      B.proj = EG.proj ∧ B.action = EG.action G ∧ NumerablePrincipal B) ∧
    ContractibleSpace (EG G) ∧
    ∀ (X : Type v) [TopologicalSpace X] (A : X → G → X),
      (∀ x, A x 1 = x) → (∀ x a b, A (A x a) b = A x (a * b)) →
      Continuous (fun z : X × G => A z.1 z.2) →
      ∀ f g : C(X, EG G),
        (∀ x a, f (A x a) = (EG.action G).act (f x) a) →
        (∀ x a, g (A x a) = (EG.action G).act (g x) a) →
        f.HomotopicWith g (fun k => ∀ x a, k (A x a) = (EG.action G).act (k x) a)

end JointTopology.Bundles.Expected
