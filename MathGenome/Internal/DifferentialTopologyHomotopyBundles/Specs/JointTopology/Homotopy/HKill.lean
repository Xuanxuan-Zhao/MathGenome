import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttConn

open P202.Cellular P202Specs.Topology Set
universe u
namespace JointTopology.Homotopy.HKill.Spec

/-- TOP-04, the positive Postnikov construction. The chosen inclusion
identifies the old CW structure with a subcomplex of the new one. -/
def truncation : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X), x ∈ skeleton X 0 → ∀ n : ℕ, 1 ≤ n →
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y) (i : C(X,Y)),
      PathConnectedSpace Y ∧ i x ∈ skeleton Y 0 ∧ HCWGlueSpec.SubcomplexMap i ∧
      CWSpec.lowerBound Y (range i) (n+2) ∧
      Function.Bijective (componentMap i) ∧
      (∀ r : ℕ, r+1 ≤ n → Function.Bijective
        (higherInduced r (PointedMap.mk i (show i x = i x from rfl)))) ∧
      ∀ r : ℕ, n < r+1 → Subsingleton (HigherPi (r+1) Y (i x))

end JointTopology.Homotopy.HKill.Spec
