import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

open MeasureTheory
open scoped ENNReal

namespace Geo05.MTorusUpperSpec

open MTorusSpec MPeriodicSpec
open Specs.Geo05.MCheeger

/-- The upper bound for relaxation on the flat normed torus. The argument of
the relaxed energy is the class transported from the common Haar torus. -/
def CheegerUpperBound : Prop :=
  ∀ (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
    [BorelSpace (Flat F)] [IsProbabilityMeasure (flatMeasure F)],
    m.toDist.dist = flatDist F →
    ∀ (f : TorusL2) (G : TorusVectorL2), HasDistributionalGradient f G →
      cheegerEnergyValue (flatMeasure F)
        (Lp.compMeasurePreserving (torusEquiv F).symm
          (((torusEquiv F).measurable.measurePreserving haar).symm (torusEquiv F)) f)
        ≤ ENNReal.ofReal (fieldEnergy F G) ∧ ENNReal.ofReal (fieldEnergy F G) < ⊤

end Geo05.MTorusUpperSpec
