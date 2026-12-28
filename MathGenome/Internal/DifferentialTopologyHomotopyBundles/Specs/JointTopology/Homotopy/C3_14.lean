import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTrunc

universe u
open P202.Cellular P202Specs.Topology Function
namespace JointTopology.Homotopy.C3_14.Spec
open C3_13.Spec HTrunc.Spec

/-- A strict cone whose maps induce the Postnikov isomorphisms. -/
def strict : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X)
    (T : Tower.{u}) (f : ∀ j, PointedMap X (T.E j) x (T.x j)),
    (∀ j, PathConnectedSpace (T.E j)) →
    (∀ j, Bijective (componentMap (f j).map)) →
    (∀ n j, n+1 ≤ j → Bijective (higherInduced n (f j))) →
    (∀ j, (T.p j).map.comp (f (j+1)).map = (f j).map) →
    ∃ c : PointedMap X T.Limit x T.base,
      (∀ j, (T.proj j).map.comp c.map = (f j).map) ∧ IsWeakHomotopyEquivalence c.map

/-- Only strict compatibility on the canonical maps is needed. -/
def recovery : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X)
    (b : ℕ) (P : ∀ j, Stage x b j) (T : Tower.{u})
    (e : ∀ j, PointedMap (P j).space (T.E j) ((P j).i x) (T.x j)),
    (∀ j, IsWeakHomotopyEquivalence (e j).map) →
    (∀ j, (T.p j).map.comp ((e (j+1)).map.comp (P (j+1)).i) =
      (e j).map.comp (P j).i) →
    ∃ c : PointedMap X T.Limit x T.base,
      (∀ j, (T.proj j).map.comp c.map = (e j).map.comp (P j).i) ∧
      IsWeakHomotopyEquivalence c.map

end JointTopology.Homotopy.C3_14.Spec
