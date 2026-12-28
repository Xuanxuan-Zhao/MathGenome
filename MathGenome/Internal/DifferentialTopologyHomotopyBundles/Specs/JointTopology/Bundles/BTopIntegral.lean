import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDeRham
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation

noncomputable section
namespace JointTopology.Bundles.BTopIntegralSpec
open SmoothManifolds ModelData OrientationData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.DeRhamBridge
open P202Specs.CompactOrientation P202Specs.SingularChains
open JointTopology.OrientationSpec

/-- The ordinary real fundamental class uses the very same chart signs
as the integral, including when the tangent spaces have dimension zero. -/
def evaluation : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : JointTopology.Manifold n .euclidean M)
    (r : OrientationData.Orientation S) (s : SignedCharts S),
    RepresentsSignedCharts r.val s →
    ∀ (o : P202Specs.LocalOrientation.Orientation ℝ (P202Specs.LocalOrientation.forgetSmooth S)),
    Matches ℝ s o.val →
    ∀ (g : homology ℝ ℝ (TopCat.of M) n),
    HasLocalValues ℝ o.val Set.univ (absoluteToSupported ℝ M n g) →
    ∀ ω : smoothFormValue S n, ∃ h : ω ∈ (calculus S).closed n,
      Geo0702.Cohomology.Spec.eval ℝ (TopCat.of M) n
        (comparisonValue S n (deRhamClassValue S n ⟨ω, h⟩)) g =
        integrateValue r ω (isClosed_closure.isCompact)

end JointTopology.Bundles.BTopIntegralSpec
