import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

noncomputable section
open scoped Manifold
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
namespace Specs.IndexGeometry.GEO12.HeatCoordinateConnection

def centeredConnection : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Heat.Data E) (_μ : Heat.Volume A.g) (x : M),
    let G := fun y => gram A.g y (chartBasis x y)
    let H := (G x)⁻¹
    let partialAt := fun (i : Fin M.dim) (u : M → ℝ) =>
      fderiv ℝ (u ∘ (extChartAt M.model x).symm) (extChartAt M.model x x) (Pi.single i 1)
    let Γ := fun (i j k : Fin M.dim) => ∑ l, H i l *
      ((partialAt j (fun y => G y k l) + partialAt k (fun y => G y l j) - partialAt l (fun y => G y j k)) / 2)
    (∀ i, chartBasis x x i = basis x i) ∧
    (∀ i, ∀ y ∈ chartDomain x, coordField x i y = chartBasis x y i) ∧
    (∀ j k, leviCivita A.g (coordField x k) x (basis x j) =
      ∑ i, Γ i j k • basis x i)

end Specs.IndexGeometry.GEO12.HeatCoordinateConnection
