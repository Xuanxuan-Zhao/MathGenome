import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData

/-! The definitions of maximal abelian subspaces, restricted roots, regular elements,
and rank in GEO-11, D01.10. -/

namespace Specs.GeoEleven.D01.RestrictedRootDefs

open Specs.GeoEleven.D01.CartanData (Data pValue)

universe u

abbrev AbelianSubspaceType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], Submodule ℝ L → Prop

/-- An abelian real linear subspace, tested by the bracket in the ambient Lie algebra. -/
def isAbelianSubspaceValue : AbelianSubspaceType.{u} :=
  fun _ _ _ a => ∀ x ∈ a, ∀ y ∈ a, ⁅x, y⁆ = 0

abbrev MaximalAbelianType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], Data L → Submodule ℝ L → Prop

/-- Maximality among the abelian linear subspaces contained in the negative
eigenspace of the Cartan involution. -/
def isMaximalAbelianValue : MaximalAbelianType.{u} :=
  fun L _ _ d a =>
    a ≤ pValue L d ∧ isAbelianSubspaceValue L a ∧
      ∀ b : Submodule ℝ L, b ≤ pValue L d → isAbelianSubspaceValue L b → a ≤ b → b ≤ a

abbrev RootSpaceType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    (a : Submodule ℝ L), (a →ₗ[ℝ] ℝ) → Submodule ℝ L

/-- The joint eigenspace of the adjoint action of `a` for the real weight `χ`. -/
def rootSpaceValue : RootSpaceType.{u} :=
  fun L _ _ a χ => ⨅ H : a, Module.End.eigenspace (LieModule.toEnd ℝ L L (H : L)) (χ H)

abbrev RestrictedRootsType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    (a : Submodule ℝ L), Set (a →ₗ[ℝ] ℝ)

/-- The nonzero real weights whose joint eigenspaces are nonzero. -/
def restrictedRootsValue : RestrictedRootsType.{u} :=
  fun L _ _ a => {χ | χ ≠ 0 ∧ rootSpaceValue L a χ ≠ ⊥}

abbrev RegularType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L]
    (a : Submodule ℝ L), a → Prop

/-- Regularity means avoiding the kernels of all restricted roots. -/
def isRegularValue : RegularType.{u} :=
  fun L _ _ a H => ∀ χ ∈ restrictedRootsValue L a, χ H ≠ 0

abbrev RankType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a → ℕ

/-- The rank computed from a chosen maximal abelian subspace. -/
noncomputable def rankValue : RankType.{u} :=
  fun _ _ _ _ _ a _ => Module.finrank ℝ a

end Specs.GeoEleven.D01.RestrictedRootDefs
