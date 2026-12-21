import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Basic.Real.Basic

namespace Specs.GeoEleven.C05.CompactLieSplit

universe u

/-- The orthogonal complement of the derived ideal for a positive ad-invariant
real inner product is the center. -/
def derivedOrthogonalEqCenter : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm →
    (∀ x : L, x ≠ 0 → 0 < B x x) → B.lieInvariant L →
    B.orthogonal (LieAlgebra.derivedSeries ℝ L 1).toSubmodule =
      (LieAlgebra.center ℝ L).toSubmodule

/-- The center and the derived ideal form an internal direct sum of Lie ideals.
The orthogonality of these summands is expressed by `derivedOrthogonalEqCenter`. -/
def centerIsComplDerived : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm →
    (∀ x : L, x ≠ 0 → 0 < B x x) → B.lieInvariant L →
    IsCompl (LieAlgebra.center ℝ L) (LieAlgebra.derivedSeries ℝ L 1)

/-- The intrinsic Lie algebra center of the derived ideal is zero. -/
def derivedCenterEqBot : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm →
    (∀ x : L, x ≠ 0 → 0 < B x x) → B.lieInvariant L →
    LieAlgebra.center ℝ (LieAlgebra.derivedSeries ℝ L 1) = ⊥

end Specs.GeoEleven.C05.CompactLieSplit
