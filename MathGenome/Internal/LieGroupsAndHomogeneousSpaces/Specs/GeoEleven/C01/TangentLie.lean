import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LeftInvariant

open scoped ContDiff Manifold

namespace Specs.GeoEleven.TangentLie

/-- The canonical bracket makes the identity tangent space a Lie ring. -/
def tangentLieRingType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    LieRing (GroupLieAlgebra 𝓘(ℝ, E) G)

noncomputable def tangentLieRingValue : tangentLieRingType := by
  intro E G _ _ _ _ _ _ _
  letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simp)
  exact (inferInstance : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G))

/-- The real Lie algebra structure on the identity tangent space, using its existing module. -/
def tangentLieAlgebraType : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := tangentLieRingValue (E := E) (G := G)
    LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/-- The canonical Lie algebra structure with the bracket from left-invariant fields. -/
noncomputable def tangentLieAlgebraValue : tangentLieAlgebraType := by
  intro E G _ _ _ _ _ _ _
  letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by simp)
  exact instLieAlgebraGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)

/-- The tangent bracket is the field bracket of the two left-invariant extensions
evaluated at the identity. -/
def tangentLieBracketType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    let extend (v : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
      mfderiv I I (LieGroups.leftTranslationValue g) (1 : G) v
    ∀ v w : GroupLieAlgebra I G, ⁅v, w⁆ = Fields.fieldBracketValue I (extend v) (extend w) 1

/-- Taking the left-invariant extension of the tangent bracket gives the bracket
of the extended fields everywhere. -/
def leftInvariantExtension_bracketType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    let extend (v : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
      mfderiv I I (LieGroups.leftTranslationValue g) (1 : G) v
    ∀ v w : GroupLieAlgebra I G,
      extend ⁅v, w⁆ = Fields.fieldBracketValue I (extend v) (extend w)

end Specs.GeoEleven.TangentLie
