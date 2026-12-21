import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRootDefs
import Mathlib.Algebra.DirectSum.Module

/-! The Lie algebra decomposition in GEO-11, D01.10. -/

namespace Specs.GeoEleven.D01.RestrictedRoots

open CartanData (Data cartanFormValue kValue pValue)
open RestrictedRootDefs (isMaximalAbelianValue rootSpaceValue restrictedRootsValue)

universe u

def ExistsMaximalAbelian : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L),
    ∃ a : Submodule ℝ L, isMaximalAbelianValue L d a

/-- The zero weight and the restricted roots give an internal direct sum. The family
is indexed by the whole dual, with all other summands equal to zero. -/
def RootSpaceDirectSum : Prop := by
  classical
  exact
    ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
      (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
      DirectSum.IsInternal (rootSpaceValue L a)

def FiniteRestrictedRoots : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    (restrictedRootsValue L a).Finite

def RootSpaceOrthogonal : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ ⦃χ ψ : a →ₗ[ℝ] ℝ⦄, χ ≠ ψ →
      ∀ x ∈ rootSpaceValue L a χ, ∀ y ∈ rootSpaceValue L a ψ,
        cartanFormValue L d.theta x y = 0

def ThetaRootSpace : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ χ : a →ₗ[ℝ] ℝ,
      (rootSpaceValue L a χ).map d.theta.toLinearEquiv.toLinearMap = rootSpaceValue L a (-χ)

def BracketRootSpace : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ (χ ψ : a →ₗ[ℝ] ℝ) (x y : L),
      x ∈ rootSpaceValue L a χ → y ∈ rootSpaceValue L a ψ →
      ⁅x, y⁆ ∈ rootSpaceValue L a (χ + ψ)

/-- The zero weight space splits into the chosen subspace and its centralizer in
the positive Cartan eigenspace. Its intersection with the negative eigenspace is
exactly the chosen subspace. -/
def ZeroRootSpace : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    let zeroSpace := rootSpaceValue L a 0
    let compactCentralizer := kValue L d ⊓ zeroSpace
    (zeroSpace ⊓ pValue L d = a) ∧
      Disjoint a compactCentralizer ∧ a ⊔ compactCentralizer = zeroSpace

end Specs.GeoEleven.D01.RestrictedRoots
