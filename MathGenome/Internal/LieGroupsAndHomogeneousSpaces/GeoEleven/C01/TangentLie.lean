import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FieldBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LeftInvariant
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.TangentLie

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [FiniteDimensional ℝ E] in
private theorem lieGroup_minSmoothness : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The identity tangent space of a finite-dimensional real smooth Lie group is a Lie ring. -/
noncomputable instance (priority := 90) tangentLieRing :
    LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  letI := lieGroup_minSmoothness (E := E) (G := G)
  infer_instance

/-- This Lie ring is a Lie algebra for the inherited real scalar multiplication. -/
noncomputable instance (priority := 90) tangentLieAlgebra :
    LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  letI := lieGroup_minSmoothness (E := E) (G := G)
  exact instLieAlgebraGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)

end

theorem tangentLieBracket : tangentLieBracketType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I extend v w
  exact GroupLieAlgebra.bracket_def v w

theorem leftInvariantExtension_bracket : leftInvariantExtension_bracketType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I extend v w
  let _ := lieGroup_minSmoothness (E := E) (G := G)
  exact mulInvariantVector_mlieBracket v w

end GeoEleven
