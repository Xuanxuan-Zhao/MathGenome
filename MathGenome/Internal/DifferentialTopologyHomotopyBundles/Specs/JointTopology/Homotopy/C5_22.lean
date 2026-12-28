import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_20

open scoped unitInterval
universe u
namespace JointTopology.Homotopy.Equivariant.Spec

def whitehead : Prop :=
  ∀ {G X Y : Type u} [Group G] [Finite G]
    [TopologicalSpace X] [CompactlyGeneratedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [TopologicalSpace Y] [CompactlyGeneratedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (f : rawMap G X Y), hasCellOrbits G X → hasCellOrbits G Y → weakOnFixed f →
    ∃ (r : rawMap G Y X) (H : C(I × X, X)) (K : C(I × Y, Y)),
      (∀ (g : G) t x, H (t,g • x) = g • H (t,x)) ∧
      (∀ (g : G) t y, K (t,g • y) = g • K (t,y)) ∧
      (∀ x, H (0,x) = r.val (f.val x)) ∧ (∀ x, H (1,x) = x) ∧
      (∀ y, K (0,y) = f.val (r.val y)) ∧ (∀ y, K (1,y) = y)
end JointTopology.Homotopy.Equivariant.Spec
