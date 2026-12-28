import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFibration

open P202Specs.Topology Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BPrincipalRange
universe u

/-- Comparison for a principal bundle map, including path components and
all source basepoints. The index of higherInduced is degree minus one. -/
def comparisonType : Prop :=
  ∀ {B E Y T G : Type u} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace Y] [TopologicalSpace T] [Group G] [TopologicalSpace G]
    (P : PrincipalBundle G B E) (Q : PrincipalBundle G Y T),
    NumerablePrincipal P → NumerablePrincipal Q →
    ∀ (f : C(B,Y)), PrincipalMap P Q f → ∀ k : ℕ, 1 ≤ k →
    PathConnectedSpace E →
    (∀ n : ℕ, n < k → ∀ e : E, Subsingleton (HigherPi (n+1) E e)) →
    BFibration.weak T →
    Function.Bijective (componentMap f) ∧
    ∀ b : B, let l : PointedMap B Y b (f b) := ⟨f,rfl⟩
             (∀ n : ℕ, n < k → Function.Bijective (higherInduced n l)) ∧
             Function.Surjective (higherInduced k l)

end JointTopology.Bundles.BPrincipalRange
