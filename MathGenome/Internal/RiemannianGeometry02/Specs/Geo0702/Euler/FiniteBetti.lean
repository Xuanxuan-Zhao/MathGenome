import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.EulerPoincare

set_option autoImplicit false

namespace Geo0702.FiniteBetti.Spec

open CategoryTheory.Limits SmoothManifolds.AtlasData P202.MetricData
open P202Specs.SingularChains P202Specs.EulerPoincare
open Geo0702.Cohomology.Spec

universe u

/-- The rational and real singular groups of a compact boundaryless Riemannian
manifold are finite dimensional and vanish above a common bound. Their four
Betti numbers agree, and the real cohomological Euler sum is the rational
homological Euler characteristic. -/
def finiteBetti_type : Prop :=
  ∀ {d : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold d .euclidean M) (g : RiemannianMetric S),
    ∃ hQ : HomologyFiniteType ℚ M,
      (∀ j : ℤ,
        FiniteDimensional ℚ (homology ℚ ℚ (TopCat.of M) j) ∧
        FiniteDimensional ℝ (homology ℝ ℝ (TopCat.of M) j) ∧
        FiniteDimensional ℚ (Absolute ℚ (TopCat.of M) j) ∧
        FiniteDimensional ℝ (Absolute ℝ (TopCat.of M) j)) ∧
      (∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        IsZero (homology ℚ ℚ (TopCat.of M) (j : ℤ)) ∧
        IsZero (homology ℝ ℝ (TopCat.of M) (j : ℤ)) ∧
        IsZero (Absolute ℚ (TopCat.of M) (j : ℤ)) ∧
        IsZero (Absolute ℝ (TopCat.of M) (j : ℤ))) ∧
      (∀ j : ℤ,
        Module.finrank ℚ (homology ℚ ℚ (TopCat.of M) j) =
          Module.finrank ℚ (Absolute ℚ (TopCat.of M) j) ∧
        Module.finrank ℚ (Absolute ℚ (TopCat.of M) j) =
          Module.finrank ℝ (Absolute ℝ (TopCat.of M) j) ∧
        Module.finrank ℝ (Absolute ℝ (TopCat.of M) j) =
          Module.finrank ℝ (homology ℝ ℝ (TopCat.of M) j)) ∧
      (∑ᶠ j : ℕ, (-1 : ℤ)^j * (Module.finrank ℝ (Absolute ℝ (TopCat.of M) (j : ℤ)) : ℤ)) =
        topologicalEuler M hQ

end Geo0702.FiniteBetti.Spec
