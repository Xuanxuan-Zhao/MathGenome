import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAlgebra
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.Homotopy.HAlgebra
universe u v w

abbrev RationalCDGA : Type (u+1) := CDGA.{u}

abbrev Morphism : CDGA.{u} → CDGA.{v} → Type (max u v) := CDGA.Hom.{u,v}

abbrev CohomologyRing : CDGA.{u} → Type u := CDGA.Cohomology.{u}

abbrev CohomologyPiece : (A : CDGA.{u}) → ℕ → Submodule ℚ A.Cohomology := CDGA.cohomologyGrade.{u}

abbrev InducedMap : {A : CDGA.{u}} → {B : CDGA.{v}} → CDGA.Hom A B → (A.Cohomology →ₐ[ℚ] B.Cohomology) := @CDGA.Hom.onCohomology.{u,v}

abbrev QuasiIsomorphism : {A : CDGA.{u}} → {B : CDGA.{v}} → CDGA.Hom A B → Prop := @CDGA.Hom.IsQuasiIso.{u,v}

abbrev TensorPiece : (A : CDGA.{u}) → (B : CDGA.{v}) → ℕ → Submodule ℚ (A.Tensor B) := CDGA.tensorGrade.{u,v}

abbrev TensorDifferential : (A : CDGA.{u}) → (B : CDGA.{v}) → A.Tensor B →ₗ[ℚ] A.Tensor B := CDGA.tensorD.{u,v}

abbrev TensorMultiplication : (A : CDGA.{u}) → (B : CDGA.{v}) → A.Tensor B → A.Tensor B → A.Tensor B := CDGA.tensorMul.{u,v}

abbrev TensorUnit : (A : CDGA.{u}) → (B : CDGA.{v}) → A.Tensor B := CDGA.tensorOne.{u,v}

abbrev SignedTensor : CDGA.{u} → CDGA.{v} → CDGA.{w} → Type (max u v w) := CDGA.TensorPresentation.{u,v,w}

abbrev FreeAlgebra : (V : ℕ → Type u) → [∀ i, AddCommGroup (V i)] → [∀ i, Module ℚ (V i)] → Type u := @Lambda.{u}

abbrev FreeGenerator : (V : ℕ → Type u) → [∀ i, AddCommGroup (V i)] → [∀ i, Module ℚ (V i)] → (i : ℕ) → V i →ₗ[ℚ] Lambda V := @generator.{u}

abbrev FreePiece : (V : ℕ → Type u) → [∀ i, AddCommGroup (V i)] → [∀ i, Module ℚ (V i)] → ℕ → Submodule ℚ (Lambda V) := @lambdaGrade.{u}

abbrev Augment : CDGA.{u} → Type u := Augmentation.{u}

abbrev IndecomposableSpace : {R : Type u} → [Ring R] → [Algebra ℚ R] → (ε : R →ₐ[ℚ] ℚ) → Type u := @Indecomposables.{u}

abbrev IndecomposableProjection : {R : Type u} → [Ring R] → [Algebra ℚ R] → (ε : R →ₐ[ℚ] ℚ) → augmentationIdeal ε →ₗ[ℚ] Indecomposables ε := @toIndecomposables.{u}

end JointTopology.Homotopy.HAlgebra

namespace JointTopology.Homotopy.CDGA
open scoped TensorProduct

private theorem koszul (i j : ℕ) :
    (1 : ℚ) - 1/2 * ((1 - (-1)^i) * (1 - (-1)^j)) = (-1)^(i*j) := by
  rw [pow_mul]
  rcases neg_one_pow_eq_or ℚ i with h | h
  · simp [h]
  · rw [h]
    ring

variable (A B : CDGA) {i j : ℕ}

theorem tensorD_tmul {a : A} (ha : a ∈ A.grade i) (b : B) :
    A.tensorD B (a ⊗ₜ[ℚ] b) =
      A.d a ⊗ₜ[ℚ] b + ((-1 : ℚ)^i) • (a ⊗ₜ[ℚ] B.d b) := by
  simp [tensorD, A.parity_mem ha, TensorProduct.smul_tmul']

theorem tensorMul_tmul (a : A) {b : B} {c : A} (d : B)
    (hb : b ∈ B.grade i) (hc : c ∈ A.grade j) :
    A.tensorMul B (a ⊗ₜ[ℚ] b) (c ⊗ₜ[ℚ] d) =
      ((-1 : ℚ)^(i*j)) • ((a*c) ⊗ₜ[ℚ] (b*d)) := by
  simp only [tensorMul, TensorProduct.map_tmul, LinearMap.id_apply,
    B.parity_mem hb, A.parity_mem hc, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have hs (x : A.Tensor B) (r : ℚ) : x - r • x = (1-r) • x := by
    rw [sub_smul, one_smul]
  rw [hs, hs, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, hs, mul_assoc (1/2 : ℚ), koszul]

end JointTopology.Homotopy.CDGA
