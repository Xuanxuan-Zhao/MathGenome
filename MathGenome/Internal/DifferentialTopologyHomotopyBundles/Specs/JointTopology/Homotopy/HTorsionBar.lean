import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM

open P202.Cellular P202Specs.SingularChains CategoryTheory.Limits
universe u v w
namespace JointTopology.Homotopy.HTorsionBar

def acyclicSpec : Prop :=
  ∀ (P : Set Nat.Primes) (R : Type w) [CommRing R]
    [IsLocalization (HLocalData.Spec.denominators P) R]
    (T : Type v) [AddCommGroup T],
    (∀ t : T, ∃ s : HLocalData.Spec.denominators P, s.val • t = 0) →
    ∀ (X : Type u) [TopologicalSpace X] [CWStructure X],
    HEM.Spec.Model (Multiplicative T) 0 X →
    ∀ n : ℤ, IsZero (reducedHomology R R (TopCat.of X) n)

end JointTopology.Homotopy.HTorsionBar
