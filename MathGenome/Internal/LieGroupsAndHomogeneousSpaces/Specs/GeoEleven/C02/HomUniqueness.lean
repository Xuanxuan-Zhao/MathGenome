import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups

open scoped Manifold ContDiff

namespace Specs.GeoEleven.HomUniqueness

/-- A smooth homomorphism out of a connected Lie group is determined by its
differential at the identity. -/
def hom_eq_of_differential_eqType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f g : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g →
      LieGroups.groupHomDifferentialValue (E := E) (F := F) f =
        LieGroups.groupHomDifferentialValue (E := E) (F := F) g → f = g

/-- Smooth homomorphisms in opposite directions between connected Lie groups
are inverse isomorphisms when their identity differentials are inverse. -/
def exists_smoothGroupIso_of_inverse_differentialsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [ConnectedSpace H],
    ∀ (f : G →* H) (g : H →* G), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g →
      (LieGroups.groupHomDifferentialValue (E := F) (F := E) g).comp
          (LieGroups.groupHomDifferentialValue (E := E) (F := F) f) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) →
      (LieGroups.groupHomDifferentialValue (E := E) (F := F) f).comp
          (LieGroups.groupHomDifferentialValue (E := F) (F := E) g) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (1 : H)) →
      ∃ e : LieGroups.SmoothGroupIsoValue (E := E) (F := F) G H,
        e.val.toMonoidHom = f ∧ e.val.symm.toMonoidHom = g

end Specs.GeoEleven.HomUniqueness
