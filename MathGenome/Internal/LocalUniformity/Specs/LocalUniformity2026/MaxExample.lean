import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MaxKernel

namespace LocalUniformity.MaxExampleSpec

open EulerSpec MaxKernelSpec

/-- The example (f(n)=n^{3iL}) is eligible for the comparison. -/
def twistAdmissibleStatement : Prop :=
  ∀ L : ℝ, OneBounded (archimedeanTwist (3 * L)) ∧
    CompletelyMultiplicative (archimedeanTwist (3 * L)) ∧
    archimedeanTwist (3 * L) 1 = 1

/-- At (t=3L), the Dirichlet series equals the positive real zeta value. -/
def valueStatement : Prop :=
  ∀ L : ℝ, 0 < L →
    dirichletSeries (archimedeanTwist (3 * L)) (vertical (abscissa L) (3 * L)) =
      riemannZeta (abscissa L : ℂ) ∧
    ‖dirichletSeries (archimedeanTwist (3 * L)) (vertical (abscissa L) (3 * L))‖ =
      (riemannZeta (abscissa L : ℂ)).re

def sizeStatement : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ L : ℝ, 2 ≤ L →
    A * L ≤
      ‖dirichletSeries (archimedeanTwist (3 * L)) (vertical (abscissa L) (3 * L))‖ ∧
    ‖dirichletSeries (archimedeanTwist (3 * L)) (vertical (abscissa L) (3 * L))‖ ≤ B * L

/-- The extrapolated comparison product has the claimed uniform upper bound
even for arbitrary frequencies in the maximization interval. -/
def productBoundStatement : Prop :=
  ∃ C > (0 : ℝ), ∀ L β : ℝ, 2 ≤ L → |β| ≤ L →
    ‖riemannZeta (abscissa L : ℂ)‖ ^ (3 / 4 : ℝ) *
      ‖riemannZeta (vertical (abscissa L) (3 * L - β))‖ ^ (1 / 4 : ℝ) ≤
    C * L ^ (3 / 4 : ℝ) * (Real.log L) ^ (1 / 4 : ℝ)

/-- For all sufficiently large (L), (3L) lies outside the interval
and the proposed comparison fails for every maximizing frequency. -/
def failureStatement : Prop :=
  ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    L < |3 * L| ∧ (∃ β : ℝ, Maximizes (archimedeanTwist (3 * L)) L β) ∧
    ∀ β : ℝ, Maximizes (archimedeanTwist (3 * L)) L β →
      ‖riemannZeta (abscissa L : ℂ)‖ ^ (3 / 4 : ℝ) *
        ‖riemannZeta (vertical (abscissa L) (3 * L - β))‖ ^ (1 / 4 : ℝ) <
      ‖dirichletSeries (archimedeanTwist (3 * L)) (vertical (abscissa L) (3 * L))‖

end LocalUniformity.MaxExampleSpec
