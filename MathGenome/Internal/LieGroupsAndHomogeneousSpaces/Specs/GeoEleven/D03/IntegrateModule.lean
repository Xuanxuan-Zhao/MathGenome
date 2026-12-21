import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RepresentationDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LinearExp

open scoped ContDiff Manifold TensorProduct

set_option linter.overlappingInstances false

noncomputable section

namespace Specs.GeoEleven.D03.IntegrateModule

open _root_.Specs.GeoEleven
open _root_.Specs.GeoEleven.C05

variable {E G L V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieRing L] [LieAlgebra ℝ L]

local instance : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

section Normed

variable [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [LieRingModule (Complexification.space L) V] [LieModule ℂ (Complexification.space L) V]

/-- A smooth representation with the prescribed differential under the marking. -/
def Integrates (mark : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L) (ρ : Representation ℂ G V) : Prop :=
  RepresentationDifferential.IsSmooth (E := E) ρ ∧
    ∀ (a : Complexification.space (GroupLieAlgebra 𝓘(ℝ, E) G)) (v : V),
      RepresentationDifferential.complexDifferential (E := E) ρ a v =
        ⁅ComplexLieBaseChange.mapEquiv mark a, v⁆

/-- The group action is unique with the prescribed differential and exponentiates
the eigenvalues of its real infinitesimal generators. -/
def IntegrationConclusion
    [T2Space G] [SecondCountableTopology G] [IsManifold 𝓘(ℝ, E) ∞ G]
    (mark : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L) : Prop :=
  ∃ ρ : Representation ℂ G V, Integrates mark ρ ∧
    (∀ σ : Representation ℂ G V, Integrates mark σ → σ = ρ) ∧
    ∀ (X : L) (v : V) (z : ℂ), ⁅((1 : ℂ) ⊗ₜ[ℝ] X : Complexification.space L), v⁆ = z • v →
      ρ (Exponential.expValue (E := E) (mark.symm X)) v = Complex.exp z • v

def integrateNormedModuleType : Prop :=
  ∀ {E G L V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieRing L] [LieAlgebra ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (Complexification.space L) V] [LieModule ℂ (Complexification.space L) V]
    [T2Space G] [SecondCountableTopology G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G] (mark : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L),
      IntegrationConclusion (V := V) mark

end Normed

set_option backward.isDefEq.respectTransparency false in
/-- The algebraically given finite-dimensional module needs only a coordinate norm. -/
def integrateModuleType : Prop :=
  ∀ {E G L V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (Complexification.space L) V] [LieModule ℂ (Complexification.space L) V]
    [T2Space G] [SecondCountableTopology G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [SimplyConnectedSpace G] (mark : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L),
    let b := Module.finBasis ℂ V
    letI := MatrixGL.basisNormValue b
    letI := MatrixGL.basisNormedSpaceValue b
    IntegrationConclusion (V := V) mark

end Specs.GeoEleven.D03.IntegrateModule
