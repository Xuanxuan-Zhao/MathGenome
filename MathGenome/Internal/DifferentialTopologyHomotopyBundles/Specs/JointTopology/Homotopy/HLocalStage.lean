import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_10

universe u w
open P202.Cellular P202Specs.Topology
namespace JointTopology.Homotopy.HLocalStage.Spec
open C3_13.Spec HTrunc.Spec JointTopology.CellChains JointTopology.LocalSystems

/-- Vanishing of the relative singular cohomology in the obstruction degrees.
The coefficient group at step r is π_(r+2), written additively. -/
def Vanishing {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)
    {Y : Type u} [TopologicalSpace Y] (y : Y) : Prop :=
  ∀ r : ℕ, let L := constant (TopCat.of X) (ModuleCat.of ℤ (HObCo.Spec.M r y))
    ∀ z : RelativeCochain (total A) L (r+3), relativeCoboundary (total A) L (r+3) z = 0 →
      ∃ t, relativeCoboundary (total A) L (r+2) t = z

/-- A single replaced tower and weak comparison work for all test pairs. -/
def extension : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [CWStructure Y] [SimplyConnectedSpace Y]
    (y : Y), y ∈ skeleton Y 0 →
    ∃ (P : ∀ n, Stage y 1 n) (T : Tower.{u})
      (e : ∀ n, PointedMap (P n).space (T.E n) ((P n).i y) (T.x n))
      (c : PointedMap Y T.Limit y T.base),
      (∀ n, IsWeakHomotopyEquivalence (e n).map) ∧
      (∀ n, (T.proj n).map.comp c.map = (e n).map.comp (P n).i) ∧
      IsWeakHomotopyEquivalence c.map ∧
      ∀ (X : Type w) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
        (A : Subcomplex X), A.carrier.Nonempty → Vanishing A y →
        ∀ a : C(A,Y), ∃ h : C(X,T.Limit), ∀ z : A, h z.val = c.map (a z)
end JointTopology.Homotopy.HLocalStage.Spec
