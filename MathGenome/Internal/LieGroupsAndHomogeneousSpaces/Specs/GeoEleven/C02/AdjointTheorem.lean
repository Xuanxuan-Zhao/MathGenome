import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AdKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.HomUniqueness

open scoped ContDiff Manifold

namespace Specs.GeoEleven.AdjointTheorem

/-- An element of a connected Lie group lies in the adjoint kernel exactly
when it is central. The kernel condition uses the differential of conjugation
as an endomorphism of the tangent space at the identity. -/
def adjointKernelType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], ∀ g : G,
    Adjoint.adjointLinearValue (E := E) g = 1 ↔ g ∈ Subgroup.center G

/-- Result C02.03. The exponential formula holds on all Lie groups.
Homomorphism uniqueness and the kernel identification use connectedness of
the source. -/
def adjointTheoremType.{u, v, w, z} : Prop :=
  AdExp.adjoint_expType.{u, v} ∧
    HomUniqueness.hom_eq_of_differential_eqType.{u, v, w, z} ∧
    adjointKernelType.{u, v}

end Specs.GeoEleven.AdjointTheorem
