import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AutomorphismLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.PositiveLogSmooth
import Mathlib.GroupTheory.Subgroup.Centralizer

open scoped ContDiff Manifold
open NormedSpace

noncomputable section

namespace Specs.GeoEleven.D01.AdjointPolar

open AutomorphismLie CartanData SymmetricMatrixExponential

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local notation "R" => End L
local notation "U" => (End L)ˣ
local notation "H" => identityComponentValue L
local notation "I" => 𝓘(ℝ, End L)

/-- The Cartan involution as an ambient linear unit. -/
def thetaUnit (d : Data L) : U where
  val := d.theta.toLinearEquiv.toLinearMap.toContinuousLinearMap
  inv := d.theta.toLinearEquiv.toLinearMap.toContinuousLinearMap
  val_inv := by ext x; exact d.involutive x
  inv_val := by ext x; exact d.involutive x

/-- The fixed subgroup of the Cartan involution on the adjoint group. -/
def compactSubgroupValue (d : Data L) : Subgroup U :=
  H ⊓ Subgroup.centralizer {thetaUnit d}

def adEnd : L →ₗ[ℝ] R :=
  (LinearMap.toContinuousLinearMap : (L →ₗ[ℝ] L) ≃ₗ[ℝ] R).toLinearMap.comp
    (LieAlgebra.ad ℝ L).toLinearMap

/-- In adjoint-group coordinates this is the unit with underlying operator A* A. -/
def gramUnit (d : Data L) (A : H) : U := thetaUnit d * A.val⁻¹ * thetaUnit d * A.val

/-- The same endomorphism under the norm from the Cartan inner product. -/
def cartanEnd (d : Data L) (T : R) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    L →L[ℝ] L :=
  let f : L →ₗ[ℝ] L := T.toLinearMap
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  f.toContinuousLinearMap

/-- The spectral logarithm condition specifies the inverse coordinate. -/
def logarithmCoordinate (d : Data L) (A : H) (X : pValue L d) : Prop :=
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  let P := cartanEnd d (gramUnit d A).val
  ∃ hP : PositiveDefiniteValue P,
    (positiveLogValue P hP).toLinearMap = (2 : ℝ) • LieAlgebra.ad ℝ L (X : L)

def compactSubgroupType :=
  ∀ {M : Type u} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M],
    Data M → Subgroup (End M)ˣ

def compactAndFixedType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L),
    IsCompact (compactSubgroupValue d : Set (End L)ˣ) ∧
    ∀ A : (identityComponentValue L),
      (A.val ∈ compactSubgroupValue d ↔ thetaUnit d * A.val * thetaUnit d = A.val) ∧
      (A.val ∈ compactSubgroupValue d ↔
        ∀ x y : L, cartanFormValue L d.theta (A.val.val x) (A.val.val y) =
          cartanFormValue L d.theta x y)

def gramPositiveType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (A : (identityComponentValue L)),
    gramUnit d A ∈ (identityComponentValue L) ∧
    (letI := normedAddCommGroup d
     letI := innerProductSpace d
     PositiveDefiniteValue (cartanEnd d (gramUnit d A).val))

/-- Smooth polar multiplication and its logarithmic inverse on the adjoint group. -/
def polarType : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L),
    let K := compactSubgroupValue d
    ∃ B C : Submodule ℝ (End L), ∃ b : ChartedSpace B (identityComponentValue L), ∃ c : ChartedSpace C K,
      letI := b
      letI := c
      let J := 𝓘(ℝ, B)
      let J' := 𝓘(ℝ, C)
      ∃ (_ : IsManifold J ∞ (identityComponentValue L)) (_ : LieGroup J ∞ (identityComponentValue L))
        (_ : IsManifold J' ∞ K) (_ : LieGroup J' ∞ K),
        _root_.GeoEleven.SmoothEmbedding J 𝓘(ℝ, End L) ((identityComponentValue L).subtype : (identityComponentValue L) → (End L)ˣ) ∧
        _root_.GeoEleven.SmoothEmbedding J' 𝓘(ℝ, End L) (K.subtype : K → (End L)ˣ) ∧
        Set.range (fun v => (show (End L) from
          mfderiv J' 𝓘(ℝ, End L) (fun k : K => (k.val : (End L))) 1 v)) =
          (adEnd (L := L) '' (kValue L d : Set L)) ∧
        ∃ e : (K × pValue L d) ≃ₘ⟮J'.prod 𝓘(ℝ, pValue L d), J⟯ (identityComponentValue L),
          (∀ k X, (e (k, X)).val.val = k.val.val * exp (adEnd (X : L))) ∧
          (∀ A : (identityComponentValue L), logarithmCoordinate d A (e.symm A).2)

end Specs.GeoEleven.D01.AdjointPolar
