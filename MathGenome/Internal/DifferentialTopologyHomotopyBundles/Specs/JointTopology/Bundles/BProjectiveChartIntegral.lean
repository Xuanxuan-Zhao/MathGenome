import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopIntegral

noncomputable section
namespace JointTopology.Bundles.ProjectiveChartIntegral
open SmoothManifolds OrientationData TangentBundleData LocalIntegrationData
open Specs.Geo0702.Euler.ExteriorCalculus
set_option maxHeartbeats 1000000

def resultType : Prop :=
  ∀ (G : LineIntegral.Atlas) (s : SignedCharts G.model) (r : OrientationData.Orientation G.model),
    (∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im) →
    (∀ i p, s.sign (G.chart i) (G.smooth i) p = true) →
    RepresentsSignedCharts r.val s →
    ∀ (ω : ChernWeil.ClosedForm G.model 2) (K : FiberCoordinates G.model),
    (∀ z : ℂ, coordinateCoefficient K (G.chart 0) (G.smooth 0) ω.val.val
      (G.coords (fun _ => z)) = LineIntegral.density LineIntegral.A z) →
    let := G.closed.1
    integrateValue r ω.val isClosed_closure.isCompact = LineIntegral.integralCP G LineIntegral.A

end JointTopology.Bundles.ProjectiveChartIntegral
