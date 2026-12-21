import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CoverDescent

open LieGroups

/-- A smooth homomorphism descends through a smooth covering projection exactly
when it is trivial on the covering kernel. -/
def coverDescentType : Prop :=
  ∀ {E L F G P H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace P H] [IsManifold 𝓘(ℝ, P) ∞ H] [LieGroup 𝓘(ℝ, P) ∞ H],
  ∀ (p : L →* G) (u : L →* H),
    GeoElevenSpecs.D02.BasedCover p (1 : L) (1 : G) →
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, P) ∞ u →
    (p.ker ≤ u.ker ↔
      ∃! f : G →* H, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, P) ∞ f ∧ f.comp p = u)

/-- The identity differential of the descended map is the upstairs differential
composed with the inverse of the identity differential of the projection. -/
def coverDescentDifferentialType : Prop :=
  ∀ {E L F G P H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace E L] [IsManifold 𝓘(ℝ, E) ∞ L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace P H] [IsManifold 𝓘(ℝ, P) ∞ H] [LieGroup 𝓘(ℝ, P) ∞ H],
  ∀ (p : L →* G) (u : L →* H),
    GeoElevenSpecs.D02.BasedCover p (1 : L) (1 : G) →
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, P) ∞ u →
    ∃ D : TangentSpace 𝓘(ℝ, E) (1 : L) ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (1 : G),
      D.toContinuousLinearMap = groupHomDifferentialValue (E := E) (F := F) p ∧
      ∀ f : G →* H, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, P) ∞ f → f.comp p = u →
        groupHomDifferentialValue (E := F) (F := P) f =
          (groupHomDifferentialValue (E := E) (F := P) u).comp D.symm.toContinuousLinearMap

end Specs.GeoEleven.CoverDescent
