import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RepresentationDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RepresentationTheory.Irreducible

open scoped ContDiff Manifold Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.D03.DerivedRepresentation

open RepresentationDifferential

set_option linter.overlappingInstances false

local notation "𝔤(" E "," G ")" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "𝔤ℂ(" E "," G ")" => C05.Complexification.space (𝔤(E,G))

@[local instance]
private theorem lieGroup_minSmoothness {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The group exponential acts by the operator exponential of the differential. -/
def map_expType : Prop :=
  ∀ {E G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    ∀ X : 𝔤(E,G),
      MatrixGL.endToContinuousValue (ρ (Exponential.expValue X)) =
        NormedSpace.exp (MatrixGL.endToContinuousValue (realDifferential ρ X))

/-- On an eigenvector of the differential the operator exponential acts by the scalar exponential. -/
def map_exp_apply_of_eigenType : Prop :=
  ∀ {E G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    ∀ (X : 𝔤(E,G)) (v : V) (z : ℂ), realDifferential ρ X v = z • v →
      ρ (Exponential.expValue X) v = Complex.exp z • v

/-- The invariant complex subspaces for the connected group and its complexified differential agree. -/
def invariant_iffType : Prop :=
  ∀ {E G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    ∀ S : Submodule ℂ V,
      (∀ (g : G) (v : V), v ∈ S → ρ g v ∈ S) ↔
        (∀ (X : 𝔤ℂ(E,G)) (v : V), v ∈ S → complexDifferential ρ X v ∈ S)

/-- The two notions of intertwining agree for every complex linear map. -/
def intertwines_iffType : Prop :=
  ∀ {E G V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
    IsSmooth (E := E) ρ → IsSmooth (E := E) σ →
    ∀ T : V →ₗ[ℂ] W,
      (∀ (g : G) (v : V), T (ρ g v) = σ g (T v)) ↔
        (∀ (X : 𝔤ℂ(E,G)) (v : V), T (complexDifferential ρ X v) = complexDifferential σ X (T v))

/-- Irreducibility is precisely simplicity of the lattice of Lie submodules
for the action given by the complexified differential. -/
def irreducible_iffType : Prop :=
  ∀ {E G V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    ∀ [_m : LieRingModule 𝔤ℂ(E,G) V],
      (∀ (X : 𝔤ℂ(E,G)) (v : V), ⁅X, v⁆ = complexDifferential ρ X v) →
      (ρ.IsIrreducible ↔ IsSimpleOrder (LieSubmodule ℂ 𝔤ℂ(E,G) V))

end Specs.GeoEleven.D03.DerivedRepresentation
