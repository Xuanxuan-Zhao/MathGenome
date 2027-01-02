import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Geometry

noncomputable section
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev

def gaussianProductType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (_μ : Volume A.g)
    {r₀ : ℝ} (N : Normal A.g r₀) (y : M) (s : Field E),
    E.SectionOn {z | tube A N z y} s → ∀ x, tube A N x y → ∀ t : ℝ, 0 < t →
    let r := fun z => radius A.g y ((N.e y).symm z)
    let h := fun z => (4 * Real.pi * t) ^ (-(M.dim : ℝ) / 2) *
      Real.exp (-(r z ^ 2) / (4*t))
    L A (fun z => (h z : ℂ) • s z) x =
      (h x : ℂ) • (L A s x + ((1/t : ℝ) : ℂ) • radialOp A N y s x +
        (((M.dim : ℝ)/(2*t) - r x ^ 2/(4*t^2) : ℝ) : ℂ) • s x)

end IndexGeometry.GEO12.Heat.Radial.C0303
