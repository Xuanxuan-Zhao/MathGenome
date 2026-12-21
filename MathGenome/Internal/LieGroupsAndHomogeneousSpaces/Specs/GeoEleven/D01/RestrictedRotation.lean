import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRootDefs
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! The Lie algebra calculation for the reflection representative in GEO-11, D01.11. -/

namespace Specs.GeoEleven.D01.RestrictedRotation

open CartanData (Data killingFormValue cartanFormValue kValue pValue)
open RestrictedRootDefs (isMaximalAbelianValue rootSpaceValue restrictedRootsValue)

universe u

private theorem killingRestriction_nondegenerate
    {L : Type u} [LieRing L] [LieAlgebra ℝ L] (d : Data L)
    {a : Submodule ℝ L} (ha : a ≤ pValue L d) :
    ((killingFormValue L).restrict a).Nondegenerate := by
  have positive (x : a) (hx : x ≠ 0) :
      0 < (killingFormValue L).restrict a x x := by
    have hθ := Module.End.mem_eigenspace_iff.mp (ha x.property)
    change d.theta (x : L) = (-1 : ℝ) • (x : L) at hθ
    rw [neg_one_smul] at hθ
    have h := d.positive (x : L) (fun h0 => hx (Subtype.ext h0))
    change 0 < -killingFormValue L (x : L) (d.theta (x : L)) at h
    rw [hθ, map_neg, neg_neg] at h
    exact h
  exact ⟨fun x h => by
    by_contra hx
    exact (ne_of_gt (positive x hx)) (h x), fun x h => by
    by_contra hx
    exact (ne_of_gt (positive x hx)) (h x)⟩

abbrev KillingDualType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L), a ≤ pValue L d → (a →ₗ[ℝ] ℝ) → a

/-- The unique vector in the chosen subspace whose Killing pairing gives the functional. -/
noncomputable def killingDualValue : KillingDualType.{u} :=
  fun L _ _ _ d a ha χ =>
    ((killingFormValue L).restrict a |>.toDual (killingRestriction_nondegenerate d ha)).symm χ

def KillingDualPairing : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (ha : a ≤ pValue L d)
    (χ : a →ₗ[ℝ] ℝ) (H : a),
    killingFormValue L (killingDualValue L d a ha χ : L) (H : L) = χ H

def RootBracket : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (ha : isMaximalAbelianValue L d a)
    (χ : a →ₗ[ℝ] ℝ), χ ∈ restrictedRootsValue L a →
    ∀ E ∈ rootSpaceValue L a χ, E ≠ 0 →
      ⁅E, d.theta E⁆ =
        (-cartanFormValue L d.theta E E) • (killingDualValue L d a ha.1 χ : L)

def Rotation : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (a : Submodule ℝ L) (ha : isMaximalAbelianValue L d a)
    (χ : a →ₗ[ℝ] ℝ), χ ∈ restrictedRootsValue L a →
    ∀ E ∈ rootSpaceValue L a χ, E ≠ 0 →
      let Hχ := killingDualValue L d a ha.1 χ
      let U := E + d.theta E
      let V := E - d.theta E
      let plane := Submodule.span ℝ ({(Hχ : L), V} : Set L)
      let c := 2 * cartanFormValue L d.theta E E * χ Hχ
      U ∈ kValue L d ∧ V ∈ pValue L d ∧
      (∀ H : a, ⁅U, (H : L)⁆ = (-χ H) • V) ∧
      ⁅U, V⁆ = (2 * cartanFormValue L d.theta E E) • (Hχ : L) ∧
      (∀ H : LinearMap.ker χ, ⁅U, ((H : a) : L)⁆ = 0) ∧
      0 < c ∧
      (∀ Z ∈ plane, ⁅U, Z⁆ ∈ plane) ∧
      (∀ Z ∈ plane, ⁅U, ⁅U, Z⁆⁆ = (-c) • Z)

end Specs.GeoEleven.D01.RestrictedRotation
