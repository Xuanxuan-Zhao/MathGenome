import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped ContDiff Manifold

namespace Specs.GeoEleven.InjectiveDifferential

/-- The kernel of the differential at the identity consists of the initial
velocities whose entire one-parameter subgroups lie in the group kernel. -/
def differential_eq_zero_iff_exp_mem_kerType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
      LieGroups.groupHomDifferentialValue (E := E) (F := F) f X = 0 ↔
        ∀ t : ℝ, Exponential.expValue (E := E) (t • X) ∈ f.ker

/-- A smooth injective Lie group homomorphism is an immersion, meaning that
its differential at each point is injective. -/
def injective_mfderiv_of_injectiveType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ (f : G →* H), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f → Function.Injective f →
    ∀ g : G, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f : G → H) g)


end Specs.GeoEleven.InjectiveDifferential
