import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie

open scoped ContDiff Manifold

namespace Specs.GeoEleven.MarkedIntegration


set_option linter.checkUnivs false in
def LieGroupMarkingType.{e, g, a} : Type _ :=
  ∀ (E : Type e) (G : Type g) (A : Type a)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A], Type (max e a)

/-- A marking identifies the identity tangent Lie algebra with the specified real Lie algebra. -/
noncomputable abbrev LieGroupMarkingValue.{e, g, a} : LieGroupMarkingType.{e, g, a} := by
  intro E G A _ _ _ _ _ _ _ _ _ _
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  exact GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ A

set_option linter.checkUnivs false in
def MarkedGroupIsoType.{e, f, g, h, a} : Type _ :=
  ∀ {E : Type e} {F : Type f} {G : Type g} {H : Type h} {A : Type a}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A],
    LieGroupMarkingValue E G A → LieGroupMarkingValue F H A → Type (max g h)

/-- A smooth group isomorphism whose identity differential intertwines the markings. -/
noncomputable abbrev MarkedGroupIsoValue.{e, f, g, h, a} : MarkedGroupIsoType.{e, f, g, h, a} := by
  intro E F G H A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mG mH
  exact {f : LieGroups.SmoothGroupIsoValue (E := E) (F := F) G H //
    ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G,
      mH (LieGroups.groupHomDifferentialValue f.val.toMonoidHom v) = mG v}

end Specs.GeoEleven.MarkedIntegration
