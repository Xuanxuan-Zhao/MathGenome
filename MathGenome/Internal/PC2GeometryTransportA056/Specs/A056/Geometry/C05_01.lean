import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeIndex
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped ENNReal
namespace A056.GLattice

def invTranspose {r : ℕ} (B : E r ≃ₗ[ℝ] E r) : E r ≃ₗ[ℝ] E r where
  toLinearMap := B.symm.toLinearMap.adjoint
  invFun := B.toLinearMap.adjoint
  left_inv x := by
    change B.toLinearMap.adjoint (B.symm.toLinearMap.adjoint x) = x
    apply ext_inner_right ℝ
    intro y
    simp only [LinearMap.adjoint_inner_left, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  right_inv x := by
    change B.symm.toLinearMap.adjoint (B.toLinearMap.adjoint x) = x
    apply ext_inner_right ℝ
    intro y
    simp only [LinearMap.adjoint_inner_left, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

namespace Spec

def full_lattice : Prop :=
  ∀ {r : ℕ} (B : E r ≃ₗ[ℝ] E r),
    (∀ x : E r, ∃! v : lattice B, x - (v : E r) ∈ cell B) ∧
    (∀ v : E r, euclideanVolume r ((v + ·) '' cell B) = covolume B) ∧
    covolume B = ENNReal.ofReal |B.toLinearMap.det| ∧
    (∀ C, lattice B = lattice C → covolume B = covolume C) ∧
    (∀ C, lattice C ≤ lattice B →
      0 < index (lattice B) (lattice C) ∧
      covolume C = (index (lattice B) (lattice C) : ℝ≥0∞) * covolume B) ∧
    dual (lattice B) = lattice (invTranspose B) ∧
    covolume (invTranspose B) = (covolume B)⁻¹ ∧
    dual (dual (lattice B)) = lattice B

def intrinsic_lattice : Prop :=
  ∀ {r n : ℕ} (e : E r →ₗᵢ[ℝ] E n) (B : E r ≃ₗ[ℝ] E r),
    (∀ x ∈ LinearMap.range e.toLinearMap, ∃! v : embed e (lattice B),
      x - (v : E n) ∈ spanCell e B) ∧
    (∀ v ∈ LinearMap.range e.toLinearMap,
      spanVolume e ((v + ·) '' spanCell e B) = spanVolume e (spanCell e B)) ∧
    spanVolume e (spanCell e B) = ENNReal.ofReal |B.toLinearMap.det| ∧
    (∀ C, embed e (lattice B) = embed e (lattice C) →
      spanVolume e (spanCell e B) = spanVolume e (spanCell e C)) ∧
    (∀ C, embed e (lattice C) ≤ embed e (lattice B) →
      0 < index (embed e (lattice B)) (embed e (lattice C)) ∧
      spanVolume e (spanCell e C) =
        (index (embed e (lattice B)) (embed e (lattice C)) : ℝ≥0∞) * spanVolume e (spanCell e B)) ∧
    (∀ L : Submodule ℤ (E r), spanDual e L =
      dual (embed e L) ⊓ (LinearMap.range e.toLinearMap).restrictScalars ℤ) ∧
    spanDual e (lattice B) = embed e (lattice (invTranspose B)) ∧
    spanVolume e (spanCell e (invTranspose B)) = (spanVolume e (spanCell e B))⁻¹ ∧
    dual (spanDual e (lattice B)) ⊓ (LinearMap.range e.toLinearMap).restrictScalars ℤ =
      embed e (lattice B)

end Spec
end A056.GLattice
