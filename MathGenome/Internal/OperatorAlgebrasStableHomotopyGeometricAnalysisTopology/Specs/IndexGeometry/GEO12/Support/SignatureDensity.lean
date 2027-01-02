import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators

namespace Specs.IndexGeometry.GEO12.SignatureTrace
open _root_.IndexGeometry.GEO12

/-- The measure witness includes the restricted pushforward identity in every chart
via Sobolev.DensityMeasure.formula. -/
def riemannian_density : Prop :=
  ∀ (M : Manifold), Closed M → ∀ g : RiemannianMetric M,
    ∃ d : PositiveDensity M,
      (∀ x b, d.value x b = Real.sqrt (Geometry.gram g x b).det) ∧
      Nonempty (Sobolev.DensityMeasure d) ∧
      ∀ a x : M, x ∈ chartDomain a →
        Sobolev.rho d a x = Integration.weight g a x ∧
        d.value x (chartBasis a x) = Integration.weight g a x

end Specs.IndexGeometry.GEO12.SignatureTrace
