import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped Manifold ContDiff

namespace Specs.GeoEleven.ExpNaturality

/-- The Lie group exponential commutes with every smooth group homomorphism. -/
def map_expType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
      f (Exponential.expValue (E := E) X) =
        Exponential.expValue (E := F) (LieGroups.groupHomDifferentialValue (E := E) (F := F) f X)

end Specs.GeoEleven.ExpNaturality
