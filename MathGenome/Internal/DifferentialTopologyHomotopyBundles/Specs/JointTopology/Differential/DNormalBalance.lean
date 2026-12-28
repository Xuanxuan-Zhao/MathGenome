import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalInvariant

namespace JointTopology.NormalIndex
open SmoothManifolds SectionData DoubleData
universe u

/-- Sign balance before cancellation in the proof of 5.6. A global chart
identifies the target with an open Euclidean set. In odd dimension the
given immersion itself works. -/
def balanceType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold (m+m) .euclidean N) (f : M → N),
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f → TripleFree f →
    (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    ∀ e : BundleOperationsData.TangentIndex T, e.val.source = Set.univ →
    ∀ o : DetData.SmoothOrientation T,
    ∃ g : M → N, (Odd m → g = f) ∧ IsSmoothImmersion S T g ∧ TripleFree g ∧
      (∀ x y, DoublePair g x y → TransverseDouble S T g x y) ∧
      ∃ (B : BundleDefs.NormalBundle S T g) (p : BundleDefs.NormalSection B),
        letI := (normal B).topology
        Regular (normal B).bundle p.val ∧ HasSum B o p 0

end JointTopology.NormalIndex
