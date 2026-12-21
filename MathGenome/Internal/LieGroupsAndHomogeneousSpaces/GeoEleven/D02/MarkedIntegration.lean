import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups

open scoped ContDiff Manifold

namespace GeoEleven

/-- A real Lie algebra identification from the identity tangent of a Lie group. -/
noncomputable abbrev LieGroupMarking.{e, g, a} (E : Type e) (G : Type g) (A : Type a)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A] : Type (max e a) := by
  letI := tangentLieRing (E := E) (G := G)
  letI := tangentLieAlgebra (E := E) (G := G)
  exact GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ A

/-- A Lie group isomorphism is marking-preserving when its differential at the identity,
followed by the target marking, equals the source marking. -/
noncomputable abbrev MarkedGroupIso.{e, f, g, h, a}
    {E : Type e} {F : Type f} {G : Type g} {H : Type h} {A : Type a}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (mG : LieGroupMarking E G A) (mH : LieGroupMarking F H A) : Type (max g h) :=
  {f : SmoothGroupIso (E := E) (F := F) G H //
    ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
      mH (groupHomDifferential f.val.toMonoidHom v) = mG v}

end GeoEleven
