import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra

/-! The pointwise Ricci–Weyl decomposition of C02.13. -/

namespace Geo0701.RicciDecomposition.Specs

open LinearMap (BilinForm)
open MetricTensorAlgebra.Specs

universe u

/-- The trace of the Schouten tensor is the normalized scalar curvature. -/
def metricTrace_schoutenType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hn : 3 ≤ Module.finrank ℝ V)
    (L : CovariantFour V),
    metricTrace g hg (schouten g hg hn L) =
      scalarCurvature g hg L / (2 * ((Module.finrank ℝ V : ℝ) - 1))

/-- Ricci is recovered from the Schouten tensor and its trace. -/
def ricci_eq_schoutenType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hn : 3 ≤ Module.finrank ℝ V)
    (L : CovariantFour V),
    ricci g hg L = ((Module.finrank ℝ V : ℝ) - 2) • schouten g hg hn L +
      (metricTrace g hg (schouten g hg hn L)) • g

/-- The canonical Weyl and Schouten tensors give a decomposition. -/
def weyl_decompositionType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V), IsAlgebraicCurvature L →
      IsAlgebraicCurvature (weyl g hg hn L) ∧
      IsTotallyTraceFree g hg (weyl g hg hn L) ∧
      (schouten g hg hn L).IsSymm ∧
      L = weyl g hg hn L + kulkarniNomizu (schouten g hg hn L) g

/-- The Weyl tensor and the symmetric form in the decomposition are unique as a pair. -/
def existsUnique_ricciDecompositionType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate), g.IsSymm →
    ∀ (_hn : 3 ≤ Module.finrank ℝ V) (L : CovariantFour V), IsAlgebraicCurvature L →
      ∃! p : CovariantFour V × BilinForm ℝ V,
        IsAlgebraicCurvature p.1 ∧ IsTotallyTraceFree g hg p.1 ∧ p.2.IsSymm ∧
          L = p.1 + kulkarniNomizu p.2 g

end Geo0701.RicciDecomposition.Specs
