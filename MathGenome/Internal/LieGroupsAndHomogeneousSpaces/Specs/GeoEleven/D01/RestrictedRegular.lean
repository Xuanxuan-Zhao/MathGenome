import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRoots

/-! Regular elements and their centralizers in GEO-11, D01.10. -/

namespace Specs.GeoEleven.D01.RestrictedRegular

open CartanData (Data kValue pValue)
open RestrictedRootDefs (isMaximalAbelianValue isRegularValue rootSpaceValue)

universe u

/-- Every maximal abelian subspace of the negative Cartan eigenspace has
an element outside all its restricted root kernels. -/
def ExistsRegular : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
      ∃ H : a, isRegularValue L a H

/-- For a regular element, the kernel of its adjoint action is the joint
zero weight space. It is the direct sum of the chosen subspace and its
centralizer in the positive Cartan eigenspace, and its negative part is
the chosen subspace. -/
def RegularCentralizer : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ H : a, isRegularValue L a H →
      let centralizer := LinearMap.ker (LieAlgebra.ad ℝ L (H : L))
      let zeroSpace := rootSpaceValue L a 0
      let compactCentralizer := kValue L d ⊓ zeroSpace
      centralizer = zeroSpace ∧
        centralizer ⊓ pValue L d = a ∧
        Disjoint a compactCentralizer ∧ a ⊔ compactCentralizer = centralizer

end Specs.GeoEleven.D01.RestrictedRegular
