import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DualDisk
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! AN07-D03-01. The algebraic formulas work without separation or local
convexity. On the chapter's Hausdorff locally convex spaces we take all
continuous seminorm pairs in the finite tests for openness. -/

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.D03_01Spec

def productEvalType := ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    (E →L[𝕜] 𝕜) → (F →L[𝕜] 𝕜) → (E ⊗[𝕜] F →ₗ[𝕜] 𝕜)

def productEvalValue : productEvalType :=
  fun {_ _ _} _ _ _ _ _ _ _ φ ψ =>
    TensorProduct.lift (φ.toLinearMap.smulRight ψ.toLinearMap)

def projectiveType := ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F],
    Seminorm 𝕜 E → Seminorm 𝕜 F → E ⊗[𝕜] F → ℝ

def projectiveValue : projectiveType :=
  fun {𝕜 E F} _ _ _ _ _ p q u =>
    sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
      (∑ i, x i ⊗ₜ[𝕜] y i) = u ∧ (∑ i, p (x i) * q (y i)) = r}

def injectiveType := ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    Seminorm 𝕜 E → Seminorm 𝕜 F → E ⊗[𝕜] F → ℝ

def injectiveValue : injectiveType :=
  fun {_ _ _} _ _ _ _ _ _ _ p q u =>
    sSup {r : ℝ | ∃ φ ∈ dualDisk p, ∃ ψ ∈ dualDisk q,
      ‖productEvalValue φ ψ u‖ = r}

/-- Each test has its own positive radius. The empty family is allowed. -/
def finiteTestOpen {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (a : Seminorm 𝕜 E → Seminorm 𝕜 F → E ⊗[𝕜] F → ℝ)
    (U : Set (E ⊗[𝕜] F)) : Prop :=
  ∀ u ∈ U, ∃ (n : ℕ) (p : Fin n → Seminorm 𝕜 E) (q : Fin n → Seminorm 𝕜 F)
      (r : Fin n → ℝ),
    (∀ i, Continuous (p i) ∧ Continuous (q i) ∧ 0 < r i) ∧
    ∀ v, (∀ i, a (p i) (q i) (v - u) < r i) → v ∈ U

def projectiveOpenType := ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    Set (E ⊗[𝕜] F) → Prop

def projectiveOpenValue : projectiveOpenType :=
  fun {_ _ _} _ _ _ _ _ _ _ U =>
    finiteTestOpen projectiveValue U

def injectiveOpenType := ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    Set (E ⊗[𝕜] F) → Prop

def injectiveOpenValue : injectiveOpenType :=
  fun {_ _ _} _ _ _ _ _ _ _ U =>
    finiteTestOpen injectiveValue U

def Linearization : Prop :=
  ∀ {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G),
    ∃! L : E ⊗[𝕜] F →ₗ[𝕜] G, ∀ x y, L (x ⊗ₜ[𝕜] y) = B x y

end JointAnalysis.AN07.D03_01Spec
