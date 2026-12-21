import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactLieSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.Complexification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SemisimpleAlgebra

namespace Specs.GeoEleven.C05.CompactKilling

universe u

local notation "D(" L ")" => LieAlgebra.derivedSeries ℝ L 1

/-- The intrinsic Killing form of the derived ideal is negative definite. -/
def derived_killingForm_neg_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm →
    (∀ x : L, x ≠ 0 → 0 < B x x) → B.lieInvariant L →
    ∀ x : D(L), x ≠ 0 → killingForm ℝ D(L) x x < 0

/-- The real derived ideal has zero solvable radical. -/
def derived_semisimple_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm →
    (∀ x : L, x ≠ 0 → 0 < B x x) → B.lieInvariant L →
    LieAlgebra.radical ℝ D(L) = ⊥

/-- The canonical complexification of the derived ideal has zero solvable radical. -/
def derived_complexification_semisimple_type : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
    (B : LinearMap.BilinForm ℝ L), B.IsSymm →
    (∀ x : L, x ≠ 0 → 0 < B x x) → B.lieInvariant L →
    LieAlgebra.radical ℂ (Complexification.space D(L)) = ⊥

end Specs.GeoEleven.C05.CompactKilling
