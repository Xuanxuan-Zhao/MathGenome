import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM

open P202.Cellular
universe u
namespace JointTopology.Homotopy.C3_5.Spec

/-- TOP04-3.5. The index r denotes degree r+1. -/
def existence : Prop :=
  (∀ (A : Type u) [AddCommGroup A] (r : ℕ),
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X)
      (M : HEM.Spec.Model (Multiplicative A) r X), HEM.Spec.sparse M) ∧
  (∀ (G : Type u) [Group G],
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X)
      (M : HEM.Spec.Model G 0 X), HEM.Spec.sparse M)

end JointTopology.Homotopy.C3_5.Spec
