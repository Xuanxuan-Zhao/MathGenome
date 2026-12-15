import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusLipEnergy

open MeasureTheory
open scoped ENNReal

namespace Geo05.MTorusLowerSpec

open MTorusSpec MPeriodicSpec
open Specs.Geo05.MCheeger

/-- Every finite-energy class has a periodic distributional gradient whose
squared dual-norm energy is bounded above by the Cheeger energy. -/
def LowerBound : Prop :=
  ∀ (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
    [BorelSpace (Flat F)] [IsProbabilityMeasure (flatMeasure F)],
    m.toDist.dist = flatDist F →
    ∀ u : Lp ℝ 2 (flatMeasure F), cheegerEnergyValue (flatMeasure F) u < ⊤ →
      ∃ G : TorusVectorL2,
        HasDistributionalGradient
          (Lp.compMeasurePreserving (torusEquiv F)
            ((torusEquiv F).measurable.measurePreserving haar) u) G ∧
        ENNReal.ofReal (fieldEnergy F G) ≤ cheegerEnergyValue (flatMeasure F) u

end Geo05.MTorusLowerSpec
