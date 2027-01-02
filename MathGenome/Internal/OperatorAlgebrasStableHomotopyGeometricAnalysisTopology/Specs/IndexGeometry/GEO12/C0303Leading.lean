import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Geometry

namespace IndexGeometry.GEO12.Heat.Radial.C0303

def leadingExistsType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (_μ : Volume A.g)
    {r₀ : ℝ} (N : Normal A.g r₀),
    ∃ c : Coeff E, leading A N c ∧ smoothCoeff A N c ∧
      ∀ x y, tube A N x y → Function.Bijective (c x y) ∧
        ∀ w : E.fiber y, radialOp A N y (fun z => c z y w) x = 0

end IndexGeometry.GEO12.Heat.Radial.C0303
