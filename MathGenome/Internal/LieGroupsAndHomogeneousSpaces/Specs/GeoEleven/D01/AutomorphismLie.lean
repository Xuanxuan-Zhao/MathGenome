import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LinearExp
import Mathlib.Algebra.Lie.Derivation.Basic

open scoped ContDiff Manifold
open Set Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.GeoEleven.AutomorphismLie

section

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local instance coordinateNorm : NormedAddCommGroup L :=
  MatrixGL.basisNormValue (Module.finBasis ℝ L)

local instance coordinateNormedSpace : NormedSpace ℝ L :=
  MatrixGL.basisNormedSpaceValue (Module.finBasis ℝ L)

abbrev End := L →L[ℝ] L

local instance endComplete : CompleteSpace (End L) := FiniteDimensional.complete ℝ _

/-- Invertible real linear maps preserving the bracket. -/
def automorphismsValue : Subgroup (End L)ˣ where
  carrier := {A | ∀ x y : L, (A : End L) ⁅x, y⁆ = ⁅(A : End L) x, (A : End L) y⁆}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb x y
    change (a : End L) ((b : End L) ⁅x, y⁆) = _
    rw [hb x y]
    exact ha _ _
  inv_mem' := by
    intro a ha x y
    change (a⁻¹ : (End L)ˣ).val ⁅x, y⁆ =
      ⁅(a⁻¹ : (End L)ˣ).val x, (a⁻¹ : (End L)ˣ).val y⁆
    have cancel_left (z : L) : (a : End L) ((a⁻¹ : (End L)ˣ).val z) = z :=
      congrArg (fun u : (End L)ˣ => (u : End L) z) (mul_inv_cancel a)
    have cancel_right (z : L) : (a⁻¹ : (End L)ˣ).val ((a : End L) z) = z :=
      congrArg (fun u : (End L)ˣ => (u : End L) z) (inv_mul_cancel a)
    have h := ha ((a⁻¹ : (End L)ˣ).val x) ((a⁻¹ : (End L)ˣ).val y)
    change (a : End L) ⁅(a⁻¹ : (End L)ˣ).val x, (a⁻¹ : (End L)ˣ).val y⁆ =
      ⁅(a : End L) ((a⁻¹ : (End L)ˣ).val x), (a : End L) ((a⁻¹ : (End L)ˣ).val y)⁆ at h
    rw [cancel_left, cancel_left] at h
    exact (congrArg (fun z => (a⁻¹ : (End L)ˣ).val z) h.symm).trans (cancel_right _)


/-- The intrinsic identity component, regarded as a subgroup of the ambient units. -/
def identityComponentValue : Subgroup (End L)ˣ :=
  letI := topologicalGroup_of_lieGroup 𝓘(ℝ, End L) ∞ (G := (End L)ˣ)
  (Subgroup.connectedComponentOfOne (automorphismsValue L)).map (automorphismsValue L).subtype

end

def automorphismsType :=
  ∀ (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L], Subgroup (End L)ˣ

abbrev identityComponentType := automorphismsType

def automorphismsClosedType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    IsClosed (automorphismsValue L : Set (End L)ˣ)

def identityComponentClosedType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    IsClosed (identityComponentValue L : Set (End L)ˣ)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

def expPreservesLieType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (D : LieDerivation ℝ L L) (t : ℝ) (x y : L),
    let A : End L := NormedSpace.exp (t • D.toLinearMap.toContinuousLinearMap)
    A ⁅x, y⁆ = ⁅A x, A y⁆

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The Lie algebra identification is the differential of the inclusion,
viewed in the ambient vector space of endomorphisms. -/
def HasDerivationLieAlgebra (H : Subgroup (End L)ˣ) : Prop :=
  ∃ A : Submodule ℝ (End L), ∃ c : ChartedSpace A H,
    letI := c
    ∃ (m : IsManifold 𝓘(ℝ, A) ∞ H) (g : LieGroup 𝓘(ℝ, A) ∞ H),
      letI := m
      letI := g
      letI := TangentLie.tangentLieRingValue (E := A) (G := H)
      letI := TangentLie.tangentLieAlgebraValue (E := A) (G := H)
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, End L) (H.subtype : H → (End L)ˣ) ∧
      ∃ e : GroupLieAlgebra 𝓘(ℝ, A) H ≃ₗ⁅ℝ⁆ LieDerivation ℝ L L,
        ∀ v, (e v).toLinearMap.toContinuousLinearMap =
          mfderiv 𝓘(ℝ, A) 𝓘(ℝ, End L) (fun h : H => (h.val : End L)) 1 v

def automorphismLieGroupsType : Prop :=
  ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    HasDerivationLieAlgebra L (automorphismsValue L) ∧
      HasDerivationLieAlgebra L (identityComponentValue L)

end Specs.GeoEleven.AutomorphismLie
