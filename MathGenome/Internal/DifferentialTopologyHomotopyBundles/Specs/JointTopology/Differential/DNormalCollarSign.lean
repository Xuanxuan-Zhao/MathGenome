import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalFrameSign

namespace JointTopology.NormalFrame
open SmoothManifolds BundleData BundleOperationsData Filter Topology
universe u

/-- Signed time is positive along a full real collar at a transverse zero. -/
def collarSignType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N},
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f →
    ∀ (B : NormalBundle S T f) (e : TangentIndex T), e.val.source = Set.univ →
    ∀ (o : DetData.SmoothOrientation T) (p : BundleDefs.NormalSection B)
      (H : ℝ → ∀ y, BundleDefs.NormalFiber B y) (t : ℝ) (x : M) (s : ℝ),
    DoubleData.HasZeroSign B o p x s → (s = 1 ∨ s = -1) →
    (∀ᶠ r in 𝓝 t, H r = p.val) →
    PositiveAt B o H (t,x) (fun y => s * y.1)

end JointTopology.NormalFrame
