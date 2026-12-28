import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_1

open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_7.Spec
open HPi.Spec HLocalData.Spec

/-- TOP04-5.7. Index r denotes degree r+2. The isomorphism identifies
the induced homomorphism with the canonical map to the adic completion. -/
def completionExists : Prop :=
  ∀ (p : Nat.Primes) {X : Type u} [TopologicalSpace X] [CWStructure X]
    [SimplyConnectedSpace X] (x : ↥(skeleton X 0)),
    (∀ r : ℕ, Module.Finite ℤ (additivePi (r+1) X x.val) ∨
      ∃ _ : Module (atPrime p) (additivePi (r+1) X x.val),
        Module.Finite (atPrime p) (additivePi (r+1) X x.val)) →
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
      (y : ↥(skeleton Y 0)) (f : PointedMap X Y x.val y.val),
      SimplyConnectedSpace Y ∧ C5_1.Spec.pCompletion p (x := x) (y := y) f ∧
      ∀ r : ℕ, ∃ e : positivePi (r+1) Y y.val ≃*
          Multiplicative (completion p (additivePi (r+1) X x.val)),
        ∀ a, (e (induced (r+1) f a)).toAdd =
          completionMap p (additivePi (r+1) X x.val) (Additive.ofMul a)

end JointTopology.Homotopy.C5_7.Spec
