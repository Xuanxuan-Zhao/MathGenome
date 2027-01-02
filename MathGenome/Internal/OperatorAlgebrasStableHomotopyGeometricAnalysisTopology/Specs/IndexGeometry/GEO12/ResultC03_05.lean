import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_03

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_05
open Geometry Sobolev Radial Set

/-- The order-one residual and the leading coefficient, both supplied by
C03.04, determine the first two diagonal values of any such sequence. -/
def diagonalCoefficientsType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (_μ : Volume A.g)
    {r : ℝ} (P : Normal A.g r) {χ : ℝ → ℝ}, cutoff r χ →
    ∀ {u : ℕ → Coeff E}, smoothCoeff A P (u 0) → smoothCoeff A P (u 1) →
      leading A P (u 0) → residual A 1 (kernel A P χ 1 u) →
      ∀ y, u 0 y y = LinearMap.id ∧
        u 1 y y = ((scalar A.g y / 6 : ℝ) : ℂ) • LinearMap.id - A.V y

/-- C03.04 with the two diagonal identities for the same sequence. -/
def firstTwoType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
    {r : ℝ} (P : Normal A.g r) (χ : ℝ → ℝ), cutoff r χ →
    ∃ u : ℕ → Coeff E, (∀ j, smoothCoeff A P (u j)) ∧ leading A P (u 0) ∧
      (∀ y, u 0 y y = LinearMap.id ∧
        u 1 y y = ((scalar A.g y / 6 : ℝ) : ℂ) • LinearMap.id - A.V y) ∧
      ∀ N : ℕ, SmoothKernel (kernel A P χ N u) ∧ initial A μ (kernel A P χ N u) ∧
      residual A N (kernel A P χ N u) ∧
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (Q : Presentation A μ H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
        IsKernel A μ Q T K → C03_01.Evolution A μ Q T →
        ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t ∈ Ioc (0:ℝ) δ,
          (∀ x y (w : E.fiber y),
            size A x (K t x y w - kernel A P χ N u t x y w) ≤
              C * t ^ ((N:ℝ) + 1 - (M.dim:ℝ)/2) * size A y w) ∧
          (∀ x (w : E.fiber x),
            size A x ((((4 * Real.pi * t) ^ ((M.dim:ℝ)/2) : ℝ) : ℂ) • K t x x w -
              ∑ j ∈ Finset.range (N+1), (t:ℂ)^j • u j x x w) ≤
              C * t ^ (N+1) * size A x w)

end IndexGeometry.GEO12.Heat.C03_05
