import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyDensity

noncomputable section
namespace IndexGeometry.GEO12.EnergyVertical.Spec
open CompactProduct LiftBundleGeometry EnergyMetric.Spec

def adjunction : Prop :=
  ∀ {d : BundleData} (c : Corners d), ProductCorners.Compatible c → ∀ (p : Grid c)
    {δ : PositiveDensity d.M} (μ : Sobolev.DensityMeasure δ),
    EnergyDensity.ProductMeasure c μ →
    ∀ (u : d.D.total.Metric) (v : c.fourth.total.Metric)
      (h : d.H.total.Metric) (k : d.W.total.Metric),
    TensorMetric d.D c.a.h c.b.h u → TensorMetric c.fourth c.a.k c.b.k v →
    TensorMetric d.H c.a.k c.b.h h → TensorMetric d.W c.a.h c.b.k k →
    (∀ x (y : d.W.total.sections), Sobolev.l2Pair μ k Set.univ (p.pp.ver x).val y.val =
      Sobolev.l2Pair μ u Set.univ x.val (p.pm.ver y).val) ∧
    (∀ x (y : d.H.total.sections), Sobolev.l2Pair μ h Set.univ (p.mm.ver x).val y.val =
      Sobolev.l2Pair μ v Set.univ x.val (p.mp.ver y).val)
end IndexGeometry.GEO12.EnergyVertical.Spec
