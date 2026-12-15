import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorus
import Mathlib.Analysis.Calculus.FDeriv.Basic

open scoped ENNReal

namespace Geo05.MSlopeDualSpec

open MTorusSpec

/-- At a differentiability point of the periodic lift, the pointwise slope
equals the dual norm of the derivative, represented by its coordinate covector. -/
def SlopeEqualsDualNorm : Prop :=
  ∀ (F : PlaneNorm) (m : MetricSpace (Flat F)), m.toDist.dist = flatDist F →
    ∀ (f : @Specs.Geo05.MCheeger.RealLipschitzValue (Flat F) m) (x : E)
      (D : E →L[ℝ] ℝ),
      HasFDerivAt (fun y => f.1 (torusEquiv F (proj y))) D x →
      @Specs.Geo05.MCheeger.lipValue (Flat F) m f.1 (torusEquiv F (proj x)) =
        ENNReal.ofReal (dualNorm F (fun i => D (Pi.single i 1)))

end Geo05.MSlopeDualSpec
