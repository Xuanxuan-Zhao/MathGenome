import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData

open P202.Cellular P202Specs.SingularChains CategoryTheory.Limits
universe u v w
namespace JointTopology.Homotopy.C5_2

def torsionSpec : Prop :=
  ∀ (P : Set Nat.Primes) (R : Type w) [CommRing R]
    [IsLocalization (HLocalData.Spec.denominators P) R]
    (T : Type v) [AddCommGroup T],
    (∀ t : T, ∃ s : HLocalData.Spec.denominators P, s.val • t = 0) →
    ∀ (r : ℕ) (X : Type u) [TopologicalSpace X] [CWStructure X],
    HEM.Spec.Model (Multiplicative T) r X →
    ∀ n : ℤ, IsZero (reducedHomology R R (TopCat.of X) n)

def divisibleSpec : Prop :=
  ∀ (p : Nat.Primes) (D : Type v) [AddCommGroup D],
    Function.Bijective (fun d : D => p.val • d) →
    ∀ (r : ℕ) (X : Type u) [TopologicalSpace X] [CWStructure X],
      HEM.Spec.Model (Multiplicative D) r X → ∀ n : ℤ,
        IsZero (reducedHomology (ZMod p.val) (ZMod p.val) (TopCat.of X) n)

end JointTopology.Homotopy.C5_2
