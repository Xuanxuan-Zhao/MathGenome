import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra

/-! The dimension-two scalar and Gaussian curvature relation in C02.13. -/

namespace Geo0701.GaussianTraceTwo.Specs

open LinearMap (BilinForm)
open MetricTensorAlgebra.Specs

universe u

/-- A nondegenerate symmetric metric has nonzero Gram determinant in every two-dimensional basis. -/
def gramDet_ne_zeroType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    (g : BilinForm ℝ V), g.Nondegenerate → g.IsSymm →
    ∀ (b : Module.Basis (Fin 2) ℝ V),
      g (b 0) (b 0) * g (b 1) (b 1) - g (b 0) (b 1) ^ 2 ≠ 0

/-- In a two-dimensional basis the double metric contraction is twice the sectional quotient. -/
def scalarCurvature_eq_two_mul_gaussianCurvatureType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (L : CovariantFour V), IsAlgebraicCurvature L →
    ∀ (b : Module.Basis (Fin 2) ℝ V),
      scalarCurvature g hg L = 2 * gaussianCurvature g L b

/-- Every independent pair in dimension two gives a defined sectional quotient equal to half the scalar curvature. -/
def gaussianCurvature_of_independent_pairType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = 2 →
    ∀ (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (L : CovariantFour V), IsAlgebraicCurvature L →
    ∀ (X Y : V), LinearIndependent ℝ (![X, Y] : Fin 2 → V) →
      g X X * g Y Y - g X Y ^ 2 ≠ 0 ∧
      2 * L ![X, Y, X, Y] / (g X X * g Y Y - g X Y ^ 2) = scalarCurvature g hg L

/-- The Gaussian curvature is independent of the chosen two-dimensional basis. -/
def gaussianCurvature_basis_independentType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V), g.Nondegenerate → g.IsSymm →
    ∀ (L : CovariantFour V), IsAlgebraicCurvature L →
    ∀ (b b' : Module.Basis (Fin 2) ℝ V), gaussianCurvature g L b = gaussianCurvature g L b'

end Geo0701.GaussianTraceTwo.Specs
