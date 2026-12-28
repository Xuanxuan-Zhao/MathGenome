import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernLine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothGrass
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.LocalSigned

noncomputable section
namespace JointTopology.Bundles.HopfCurvature
open SmoothManifolds Frames Grass SmoothFrames ChernLine InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

/-- The smoothness witness for the identity is included in the conclusion.
Proof irrelevance identifies it with the one from projectiveCompatible. -/
def resultType : Prop :=
  ∀ (G : LineIntegral.Atlas), (∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im) →
  ∀ (C : Model) (Q : homogeneous C.H 1), Normalized C Q →
  ∀ (D : SmoothGrass.Geometry ℂ 2 1) (B : Principal C D.model (Stiefel ℂ 1 ↑(2:ℕ))),
    B.proj = spanMap →
    (∀ a g, B.action.act a g = Grass.right a g) →
    (∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
      (f : Y → Stiefel ℂ 1 ↑(2:ℕ)), IsSmooth T B.totalManifold f ↔
        ∀ i j, BundleData.SmoothOnBase T (fun y => SmoothGrass.entries (f y) i j) Set.univ) →
    ∀ F : ChernWeil.Assignment B,
    ∃ (h : IsSmooth G.model D.model id) (ω : ChernWeil.ClosedForm G.model 2)
      (K : TangentBundleData.FiberCoordinates G.model),
      deRhamPullbackValue id h 2 (F.hom 1 Q) = deRhamClassValue G.model 2 ω ∧
      ∀ z : ℂ, LocalIntegrationData.coordinateCoefficient K (G.chart 0) (G.smooth 0)
        ω.val.val (G.coords (fun _ => z)) = LineIntegral.density LineIntegral.A z

end JointTopology.Bundles.HopfCurvature
