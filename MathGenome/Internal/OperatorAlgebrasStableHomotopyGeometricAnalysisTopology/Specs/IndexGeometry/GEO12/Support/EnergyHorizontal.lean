import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyMetric

namespace IndexGeometry.GEO12.EnergyHorizontal.Spec
open CompactProduct LiftBundleGeometry Set Sobolev EnergyMetric.Spec

def localized : Prop :=
  ∀ {d : BundleData} (c : Corners d), ProductCorners.Compatible c → ∀ (_p : Grid c)
    {δ : PositiveDensity d.M} (μ : DensityMeasure δ), EnergyDensity.ProductMeasure c μ →
    ∀ (u : d.D.total.Metric) (v : c.fourth.total.Metric)
      (h : d.H.total.Metric) (k : d.W.total.Metric),
    TensorMetric d.D c.a.h c.b.h u → TensorMetric c.fourth c.a.k c.b.k v →
    TensorMetric d.H c.a.k c.b.h h → TensorMetric d.W c.a.h c.b.k k →
    (∀ i x y s t, HorizontalFormula d d.A x s i →
      HorizontalFormula c.mp c.a.op y t i →
      l2Pair μ h univ s.val y.val = l2Pair μ u univ x.val t.val) ∧
    (∀ i x y s t, HorizontalFormula c.mm c.a.op x s i →
      HorizontalFormula c.pm d.A y t i →
      l2Pair μ k univ s.val y.val = l2Pair μ v univ x.val t.val)

end IndexGeometry.GEO12.EnergyHorizontal.Spec
