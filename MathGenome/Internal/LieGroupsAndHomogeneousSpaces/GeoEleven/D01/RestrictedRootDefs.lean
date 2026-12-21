import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRootDefs

/-! Restricted-root definitions for GEO-11, D01.10. -/

namespace GeoEleven.D01.RestrictedRootDefs

open Specs.GeoEleven.D01.RestrictedRootDefs
  (AbelianSubspaceType MaximalAbelianType RootSpaceType RestrictedRootsType RegularType RankType
    isAbelianSubspaceValue isMaximalAbelianValue rootSpaceValue restrictedRootsValue isRegularValue
    rankValue)

universe u

abbrev isAbelianSubspace : AbelianSubspaceType.{u} := isAbelianSubspaceValue

abbrev isMaximalAbelian : MaximalAbelianType.{u} := isMaximalAbelianValue

abbrev rootSpace : RootSpaceType.{u} := rootSpaceValue

abbrev restrictedRoots : RestrictedRootsType.{u} := restrictedRootsValue

abbrev isRegular : RegularType.{u} := isRegularValue

noncomputable abbrev rank : RankType.{u} := rankValue

/-- A vector belongs to the restricted weight space exactly when it satisfies
the eigenvector equation for every element of the chosen subspace. -/
theorem mem_rootSpace {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {a : Submodule ℝ L} {χ : a →ₗ[ℝ] ℝ} {Z : L} :
    Z ∈ rootSpace L a χ ↔ ∀ H : a, ⁅(H : L), Z⁆ = χ H • Z := by
  simp only [rootSpace, rootSpaceValue, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    LieModule.toEnd_apply_apply]

end GeoEleven.D01.RestrictedRootDefs
