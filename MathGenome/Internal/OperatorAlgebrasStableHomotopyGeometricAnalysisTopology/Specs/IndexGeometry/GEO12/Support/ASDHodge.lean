import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev

namespace IndexGeometry.GEO12.ASD.Spec

def twoTermHodgeType : Prop :=
  ∀ {M : Manifold}, Closed M →
  ∀ {E F : SmoothBundle M ℂ} (ρ : PositiveDensity M), Sobolev.DensityMeasure ρ →
  ∀ (h : E.Metric) (k : F.Metric) (D : DifferentialOperator E F 1)
    (T : DifferentialOperator F E 1), D.Elliptic → FormalAdjoint ρ h k D T →
  ∀ {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (B : X →ₗ[ℝ] Y) (L : Y →ₗ[ℝ] X)
    (e : X × X ≃+ E.sections) (f : Y × Y ≃+ F.sections),
    (∀ (r : ℝ) x, e (r • x) = (r : ℂ) • e x) →
    (∀ (r : ℝ) y, f (r • y) = (r : ℂ) • f y) →
    (∀ x : X × X, e (-x.2, x.1) = Complex.I • e x) →
    (∀ y : Y × Y, f (-y.2, y.1) = Complex.I • f y) →
    (∀ x : X × X, D.act (e x) = f (B x.1, B x.2)) →
    (∀ y : Y × Y, T.act (f y) = e (L y.1, L y.2)) →
    FiniteDimensional ℝ (LinearMap.ker B) ∧ FiniteDimensional ℝ (LinearMap.ker L) ∧
    LinearMap.ker B ⊔ LinearMap.range L = ⊤ ∧ LinearMap.ker L ⊔ LinearMap.range B = ⊤

end IndexGeometry.GEO12.ASD.Spec
