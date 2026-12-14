import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra

namespace Geo0701.TraceFreeThree.Specs

open LinearMap (BilinForm)
open MetricTensorAlgebra.Specs

universe u

/-- In real dimension three, a totally trace-free algebraic curvature tensor vanishes
for every symmetric nondegenerate metric. -/
def eq_zero_of_totallyTraceFreeType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    Module.finrank ℝ V = 3 →
    ∀ L : CovariantFour V, IsAlgebraicCurvature L → IsTotallyTraceFree g hg L → L = 0

end Geo0701.TraceFreeThree.Specs
