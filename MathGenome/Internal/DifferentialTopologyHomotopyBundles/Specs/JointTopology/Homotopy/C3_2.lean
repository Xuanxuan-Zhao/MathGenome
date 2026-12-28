import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HGraph

universe u v
namespace JointTopology.Homotopy.C3_2.Spec
open P202.Cellular P202Specs.Topology

/-- Classification in terms of representatives. Surjectivity and the first
fiber criterion present the based bijection. Existence of based representatives
for all free classes and the second criterion present the free bijection. -/
def classification : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    (x : X) (y : Y), x ∈ skeleton X 0 → y ∈ skeleton Y 0 →
    (∀ n : ℕ, Subsingleton (HigherPi (n + 2) Y y)) →
    Function.Surjective (PointedMap.induced : PointedMap X Y x y → (Pi1 X x →* Pi1 Y y)) ∧
    (∀ f g : PointedMap X Y x y, Nonempty (f.BasedHomotopy g) ↔ f.induced = g.induced) ∧
    (∀ h : C(X,Y), ∃ f : PointedMap X Y x y, h.Homotopic f.map) ∧
    (∀ f g : PointedMap X Y x y, f.map.Homotopic g.map ↔
      ∃ c : Pi1 Y y, ∀ a, f.induced a * c = c * g.induced a)

end JointTopology.Homotopy.C3_2.Spec
