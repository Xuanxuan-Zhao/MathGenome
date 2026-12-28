import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData

open P202.Cellular P202Specs.SingularChains CategoryTheory.Limits
namespace JointTopology.Homotopy.HDivisibleBar
universe u v

/-- The degree-one Eilenberg–MacLane case of TOP04, Lemma 5.2. -/
def acyclicSpec : Prop :=
  ∀ (p : Nat.Primes) (D : Type v) [AddCommGroup D],
    Function.Bijective (fun d : D => p.val • d) →
    ∀ (X : Type u) [TopologicalSpace X] [CWStructure X],
      HEM.Spec.Model (Multiplicative D) 0 X → ∀ n : ℤ,
        IsZero (reducedHomology (ZMod p.val) (ZMod p.val) (TopCat.of X) n)

end JointTopology.Homotopy.HDivisibleBar
