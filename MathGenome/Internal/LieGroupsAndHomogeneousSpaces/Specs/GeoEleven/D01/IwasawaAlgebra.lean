import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRoots
import Mathlib.Algebra.Lie.Nilpotent

/-! The Lie algebra and ordered basis used in GEO-11, D01.12. -/

namespace Specs.GeoEleven.D01.IwasawaAlgebra

open CartanData (Data kValue cartanFormValue)
open RestrictedRootDefs (rootSpaceValue isMaximalAbelianValue isRegularValue)

universe u

abbrev PositiveSubspaceType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] (a : Submodule ℝ L), a → Submodule ℝ L

/-- The sum of all joint weight spaces with strictly positive value at the chosen element. -/
def positiveSubspaceValue : PositiveSubspaceType.{u} :=
  fun L _ _ a H₀ => ⨆ χ : {χ : a →ₗ[ℝ] ℝ // 0 < χ H₀}, rootSpaceValue L a χ

def PositiveIndependent : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (_ : isMaximalAbelianValue L d a)
    (H₀ : a), isRegularValue L a H₀ →
    iSupIndep (fun χ : {χ : a →ₗ[ℝ] ℝ // 0 < χ H₀} => rootSpaceValue L a χ)

def LinearDecomposition : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (_ : isMaximalAbelianValue L d a)
    (H₀ : a), isRegularValue L a H₀ →
    Disjoint a (positiveSubspaceValue L a H₀) ∧
      IsCompl (kValue L d) (a ⊔ positiveSubspaceValue L a H₀)

def NormalizesPositive : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (_ : isMaximalAbelianValue L d a)
    (H₀ : a), isRegularValue L a H₀ →
    ∀ x ∈ a, ∀ y ∈ positiveSubspaceValue L a H₀, ⁅x, y⁆ ∈ positiveSubspaceValue L a H₀

def NilpotentPositive : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (_ : isMaximalAbelianValue L d a)
    (H₀ : a), isRegularValue L a H₀ →
    ∃ n : LieSubalgebra ℝ L, n.toSubmodule = positiveSubspaceValue L a H₀ ∧
      LieRing.IsNilpotent n

/-- Joint eigenvectors arranged in nonincreasing order of weight at `H₀`.
The eigenvector equations give the diagonal entries of `ad H`. The final
condition expresses strict upper triangularity using row and column coordinates. -/
def OrderedJointBasis : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (_ : isMaximalAbelianValue L d a)
    (H₀ : a), isRegularValue L a H₀ →
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ L)) ℝ L)
      (χ : Fin (Module.finrank ℝ L) → a →ₗ[ℝ] ℝ),
      (∀ i j, cartanFormValue L d.theta (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i, b i ∈ rootSpaceValue L a (χ i)) ∧
      Antitone (fun i => χ i H₀) ∧
      (∀ x ∈ positiveSubspaceValue L a H₀, ∀ i j, j ≤ i → b.repr ⁅x, b j⁆ i = 0)

end Specs.GeoEleven.D01.IwasawaAlgebra
