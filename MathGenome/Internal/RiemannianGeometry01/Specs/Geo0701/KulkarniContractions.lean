import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra

/-! Pointwise contraction identities in the slot convention of C02.13. -/

namespace Geo0701.KulkarniContractions.Specs

open LinearMap (BilinForm)
open MetricTensorAlgebra.Specs

universe u

/-- The Kulkarni–Nomizu product of symmetric forms has the curvature symmetries. -/
def isAlgebraicCurvature_kulkarniNomizuType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V]
    (S T : BilinForm ℝ V), S.IsSymm → T.IsSymm →
    IsAlgebraicCurvature (kulkarniNomizu S T)

/-- Contract the first and third slots of the product with the metric. -/
def ricci_kulkarniNomizuType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    2 ≤ Module.finrank ℝ V →
    ∀ (S : BilinForm ℝ V), S.IsSymm →
      ricci g hg (kulkarniNomizu S g) =
        ((Module.finrank ℝ V : ℝ) - 2) • S + (metricTrace g hg S) • g

/-- Take the metric trace of the Ricci contraction of the product. -/
def scalarCurvature_kulkarniNomizuType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    2 ≤ Module.finrank ℝ V →
    ∀ (S : BilinForm ℝ V), S.IsSymm →
      scalarCurvature g hg (kulkarniNomizu S g) =
        2 * ((Module.finrank ℝ V : ℝ) - 1) * metricTrace g hg S

/-- The Ricci contraction of an algebraic curvature tensor is symmetric. -/
def ricci_isSymmType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (L : CovariantFour V), IsAlgebraicCurvature L → (ricci g hg L).IsSymm

/-- For an algebraic curvature tensor, vanishing Ricci is equivalent to
vanishing of every two-slot contraction. -/
def ricci_eq_zero_iff_isTotallyTraceFreeType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (L : CovariantFour V), IsAlgebraicCurvature L →
      (ricci g hg L = 0 ↔ IsTotallyTraceFree g hg L)

end Geo0701.KulkarniContractions.Specs
