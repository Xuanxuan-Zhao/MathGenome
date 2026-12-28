import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_1

open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_6.Spec
open HPi.Spec HCG.Spec HLocalData.Spec C5_1.Spec

def universal (P : Set Nat.Primes) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : PointedMap X Y x y) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] [CWStructure Z] (z : ↥(skeleton Z 0)),
    rLocal P z → Function.Bijective (precompose f z.val)

def localization : Prop :=
  ∀ (P : Set Nat.Primes) {X : Type u} [TopologicalSpace X] [CWStructure X]
    [SimplyConnectedSpace X] (x : ↥(skeleton X 0)),
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
    (y : ↥(skeleton Y 0)) (f : PointedMap X Y x.val y.val),
    rLocal P y ∧ homologyEquivalence (localRing P) f ∧
    (∀ r : ℕ, ∃ e : additivePi (r+1) Y y.val ≃+
        scalarExtension (localRing P) (additivePi (r+1) X x.val),
      ∀ a, e (Additive.ofMul (induced (r+1) f a)) =
        tensorMap (localRing P) _ (Additive.ofMul a)) ∧ universal P f

/-- The two comparison maps under X are mutually inverse up to based homotopy.
Their classes are unique by the two bijections. -/
def uniqueness : Prop :=
  ∀ (P : Set Nat.Primes) {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CWStructure X] [CWStructure Y] [CWStructure Z]
    (x : ↥(skeleton X 0)) (y : ↥(skeleton Y 0)) (z : ↥(skeleton Z 0))
    (f : PointedMap X Y x.val y.val) (g : PointedMap X Z x.val z.val),
    rLocal P y → rLocal P z → universal P f → universal P g →
    ∃ (h : basedMap y.val z.val) (k : basedMap z.val y.val),
      ContinuousMap.HomotopicRel (h.val.comp f.map) g.map {x.val} ∧
      ContinuousMap.HomotopicRel (k.val.comp g.map) f.map {x.val} ∧
      ContinuousMap.HomotopicRel (k.val.comp h.val) (ContinuousMap.id Y) {y.val} ∧
      ContinuousMap.HomotopicRel (h.val.comp k.val) (ContinuousMap.id Z) {z.val}

end JointTopology.Homotopy.C5_6.Spec
