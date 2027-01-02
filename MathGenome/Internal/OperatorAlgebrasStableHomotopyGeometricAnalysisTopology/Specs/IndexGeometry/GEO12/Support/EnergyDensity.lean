import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners

noncomputable section
namespace IndexGeometry.GEO12.EnergyDensity
open CompactProduct LiftBundleGeometry MeasureTheory

def ProductMeasure {d : BundleData} (c : Corners d) {δ : PositiveDensity d.M}
    (μ : Sobolev.DensityMeasure δ) : Prop :=
  letI := borel d.X
  letI := borel d.F
  letI := borel d.M
  ∀ i, μ.μ.restrict (d.Z.region i) =
    Measure.map (d.Z.enter i) ((c.a.μ.μ.restrict (d.P.U i)).prod c.b.μ.μ)

namespace Spec
def ProductMeasureType := {d : BundleData} → Corners d →
  {δ : PositiveDensity d.M} → Sobolev.DensityMeasure δ → Prop
def productMeasureValue : ProductMeasureType := @ProductMeasure

def existsProduct : Prop :=
  ∀ {d : BundleData} (c : Corners d), ProductCorners.Compatible c →
    ∃ (δ : PositiveDensity d.M) (μ : Sobolev.DensityMeasure δ), ProductMeasure c μ
end Spec
end IndexGeometry.GEO12.EnergyDensity
