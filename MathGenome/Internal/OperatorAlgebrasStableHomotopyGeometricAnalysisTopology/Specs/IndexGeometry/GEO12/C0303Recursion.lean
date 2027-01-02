import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.C0303Leading

namespace IndexGeometry.GEO12.Heat.Radial.C0303

def coefficientsExistType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (_μ : Volume A.g)
    {r₀ : ℝ} (N : Normal A.g r₀) (m : ℕ),
    ∃ u : ℕ → Coeff E, (∀ j ≤ m, smoothCoeff A N (u j)) ∧ leading A N (u 0) ∧
      ∀ x y, tube A N x y → ∀ w : E.fiber y,
        radialOp A N y (fun z => u 0 z y w) x = 0 ∧
        ∀ j < m, radialOp A N y (fun z => u (j+1) z y w) x +
          ((j+1 : ℕ) : ℂ) • u (j+1) x y w = -L A (fun z => u j z y w) x

end IndexGeometry.GEO12.Heat.Radial.C0303
