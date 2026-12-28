import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_6

open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_9.Spec
open HPi.Spec HCG.Spec HLocalData.Spec C5_1.Spec

def rational {Z : Type u} [TopologicalSpace Z] (z : Z) : Prop :=
  SimplyConnectedSpace Z ∧ ∀ r : ℕ, Nonempty (Module ℚ (additivePi (r+1) Z z))

/-- The index r denotes homotopy degree r + 2. Test spaces need no CW structure. -/
def rationalization : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [SimplyConnectedSpace X]
    (x : ↥(skeleton X 0)),
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
    (y : ↥(skeleton Y 0)) (f : PointedMap X Y x.val y.val),
    rational y.val ∧
    (∀ r : ℕ, ∃ e : additivePi (r+1) Y y.val ≃+
        scalarExtension ℚ (additivePi (r+1) X x.val),
      ∀ a, e (Additive.ofMul (induced (r+1) f a)) =
        tensorMap ℚ _ (Additive.ofMul a)) ∧
    ∀ {Z : Type u} [TopologicalSpace Z] [Generated Z] (z : Z),
      rational z → Function.Bijective (precompose f z)

end JointTopology.Homotopy.C5_9.Spec
