import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Geo05.MTorusLipEnergySpec

open MTorusSpec MPeriodicSpec
open Specs.Geo05.MCheeger

/-- The square-integrable class of a flat-Lipschitz function on the common
Haar torus, pulled back along the measure-preserving identification. -/
abbrev pullbackLipschitzL2 (F : PlaneNorm) [MetricSpace (Flat F)]
    [CompactSpace (Flat F)] [BorelSpace (Flat F)] [IsFiniteMeasure (flatMeasure F)]
    (f : RealLipschitzValue (Flat F)) : TorusL2 :=
  Lp.compMeasurePreserving (torusEquiv F)
    ((torusEquiv F).measurable.measurePreserving haar) (lipschitzToL2Value (flatMeasure F) f)

/-- The coordinate differential of a Lipschitz function represents its
distributional gradient, and the two expressions for its energy agree. -/
def LipschitzGradientEnergy : Prop :=
  ∀ (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
    [BorelSpace (Flat F)] [IsFiniteMeasure (flatMeasure F)],
    m.toDist.dist = flatDist F → ∀ f : RealLipschitzValue (Flat F),
      ∃ G : TorusVectorL2,
        HasDistributionalGradient (pullbackLipschitzL2 F f) G ∧
        (∀ᵐ t ∂haar, ∀ i, WithLp.ofLp (G t) i = periodicPartial (f.1 ∘ torusEquiv F) i t) ∧
        lipschitzEnergyValue (flatMeasure F) f = ENNReal.ofReal (fieldEnergy F G)

/-- Each smooth periodic function supplies a Lipschitz representative in
every quotient norm metric, with the classical periodic partial derivatives
as its distributional gradient. -/
def SmoothGradientEnergy : Prop :=
  ∀ (F : PlaneNorm) [m : MetricSpace (Flat F)] [CompactSpace (Flat F)]
    [BorelSpace (Flat F)] [IsFiniteMeasure (flatMeasure F)],
    m.toDist.dist = flatDist F → ∀ (φ : T → ℝ), IsSmoothPeriodic φ →
      ∃ (f : RealLipschitzValue (Flat F)) (G : TorusVectorL2),
        f.1 = φ ∘ (torusEquiv F).symm ∧
        HasDistributionalGradient (pullbackLipschitzL2 F f) G ∧
        (∀ᵐ t ∂haar, ∀ i, WithLp.ofLp (G t) i = periodicPartial φ i t) ∧
        lipschitzEnergyValue (flatMeasure F) f = ENNReal.ofReal (fieldEnergy F G)

end Geo05.MTorusLipEnergySpec
