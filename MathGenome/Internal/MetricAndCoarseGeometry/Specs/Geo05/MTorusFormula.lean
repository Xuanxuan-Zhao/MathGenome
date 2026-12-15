import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

open MeasureTheory
open scoped ENNReal

namespace Geo05.MTorusFormulaSpec

open MTorusSpec MPeriodicSpec
open Specs.Geo05.MCheeger

/-- A class on the flat normed torus has finite Cheeger energy exactly when its
pullback to the common Haar torus belongs to periodic W¹,². -/
def FiniteEnergyIffPeriodicSobolev : Prop :=
  ∀ (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
    [BorelSpace (Flat F)] [IsProbabilityMeasure (flatMeasure F)],
    m.toDist.dist = flatDist F →
    ∀ u : Lp ℝ 2 (flatMeasure F),
      cheegerEnergyValue (flatMeasure F) u < ⊤ ↔
        IsPeriodicSobolev (Lp.compMeasurePreserving (torusEquiv F)
          ((torusEquiv F).measurable.measurePreserving haar) u)

/-- On periodic W¹,² the Cheeger energy is half the integral of the squared
dual norm of the distributional gradient. -/
def CheegerEnergyFormula : Prop :=
  ∀ (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
    [BorelSpace (Flat F)] [IsProbabilityMeasure (flatMeasure F)],
    m.toDist.dist = flatDist F →
    ∀ (u : Lp ℝ 2 (flatMeasure F)) (G : TorusVectorL2),
      HasDistributionalGradient
        (Lp.compMeasurePreserving (torusEquiv F)
          ((torusEquiv F).measurable.measurePreserving haar) u) G →
      cheegerEnergyValue (flatMeasure F) u = ENNReal.ofReal (fieldEnergy F G)

end Geo05.MTorusFormulaSpec
