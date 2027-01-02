import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyDensity

noncomputable section
namespace IndexGeometry.GEO12.EnergyCommute.Spec
open CompactProduct LiftBundleGeometry EnergyMetric.Spec

def commute : Prop :=
  ∀ {d : BundleData} (c : Corners d), ProductCorners.Compatible c → ∀ (p : Grid c)
    {δ : PositiveDensity d.M} (μ : Sobolev.DensityMeasure δ),
    EnergyDensity.ProductMeasure c μ →
    ∀ (u : d.D.total.Metric) (v : c.fourth.total.Metric)
      (h : d.H.total.Metric) (k : d.W.total.Metric),
    TensorMetric d.D c.a.h c.b.h u → TensorMetric c.fourth c.a.k c.b.k v →
    TensorMetric d.H c.a.k c.b.h h → TensorMetric d.W c.a.h c.b.k k →
    (∀ y, p.mp.hor (p.mm.ver y) = p.pm.ver (p.mm.hor y)) ∧
    (∀ y, p.pp.hor (p.pm.ver y) = p.mm.ver (p.pm.hor y))
end IndexGeometry.GEO12.EnergyCommute.Spec
