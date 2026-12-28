import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereConn

universe u
open P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.HMoore.Spec

/-- The first stage in the construction of K(A,n), with n = k+2. -/
def moore : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (k : ℕ),
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X)
      (x : X) (v : Cell X 0),
      (∀ w : Cell X 0, w = v) ∧ openCell X 0 v = {x} ∧
      (∀ j : ℕ, j ≠ 0 → j ≠ k+2 → j ≠ k+3 → IsEmpty (Cell X j)) ∧
      HSphereConn.Spec.ConnectedBelow (k+2) X ∧
      Nonempty (Additive (HigherPi (k+2) X x) ≃+ A)

end JointTopology.Homotopy.HMoore.Spec
