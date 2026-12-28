import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_1

open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_10.Spec

/-- TOP04-5.10. Inverting all primes gives the rational local condition,
including simple connectivity. Both inverse homotopies fix the vertex. -/
def rationalWhitehead : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (x : ↥(skeleton X 0)) (y : ↥(skeleton Y 0)),
    C5_1.Spec.rLocal Set.univ x → C5_1.Spec.rLocal Set.univ y →
    ∀ f : PointedMap X Y x.val y.val, HLocalData.Spec.homologyEquivalence ℚ f →
      ∃ g : PointedMap Y X y.val x.val,
        (g.map.comp f.map).HomotopicRel (ContinuousMap.id X) {x.val} ∧
        (f.map.comp g.map).HomotopicRel (ContinuousMap.id Y) {y.val}

end JointTopology.Homotopy.C5_10.Spec
