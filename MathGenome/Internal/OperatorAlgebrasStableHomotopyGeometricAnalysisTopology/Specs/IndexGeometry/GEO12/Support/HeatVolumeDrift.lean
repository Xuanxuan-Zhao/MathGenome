import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

noncomputable section
open scoped Manifold
namespace Specs.IndexGeometry.GEO12.Heat
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Heat

def volumeDriftType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g) (x : M)
    (k : Fin M.dim),
  let G := fun y => Geometry.gram A.g y (chartBasis x y)
  let H := fun y => (G y)⁻¹
  let ρ := fun y => μ.d.value y (chartBasis x y)
  let d := fun (i : Fin M.dim) (f : M → ℝ) =>
    fderiv ℝ (f ∘ (extChartAt M.model x).symm) (extChartAt M.model x x) (Pi.single i 1)
  let Γ := fun (r i j : Fin M.dim) => ∑ l, H x r l *
    ((d i (fun y => G y j l) + d j (fun y => G y l i) - d l (fun y => G y i j)) / 2)
  (∑ i, (ρ x : ℂ)⁻¹ *
    fderiv ℝ ((fun y => (ρ y : ℂ) * (-((H y i k : ℝ) : ℂ))) ∘
      (extChartAt M.model x).symm) (extChartAt M.model x x) (Pi.single i 1)) =
    ((∑ i, ∑ j, H x i j * Γ k i j : ℝ) : ℂ)

end Specs.IndexGeometry.GEO12.Heat
